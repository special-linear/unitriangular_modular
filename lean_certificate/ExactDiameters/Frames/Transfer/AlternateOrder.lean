module

public import FrameAlternates
public import ExactDiameters.Frames.Transfer.FrameRange

/-! # Selecting the least inverse block in a sign orbit -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

set_option autoImplicit false

open Cluster

variable {k q t target radius split cap limit bound j i : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {b y : E} {c : Chart} {a : ByteArray} {u : Arithmetic E}
    {ws : Paths k q E} {visit : Visit k E} {f : E → Bool} {ts : List ℕ}
    (M : Model o)

def Respects (o : Ops k q E) :=
  ∀ s b, o.block (o.flip s (o.join (o.block b) 0)) = o.block (o.flip s b)

def Least (o : Ops k q E) (y : E) :=
  ∀ s < signs k, o.col (o.flip s y) = o.col y →
    o.block (o.inv y) ≤ o.block (o.inv (o.flip s y))

theorem bit_mem {l : List ℕ} (h : (asMask l).testBit i = true) : i ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [asMask] at h
  | append_singleton l j ih =>
    rw [asMask,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.testBit_or,
      Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,Bool.or_eq_true] at h
    rcases h with h | h
    · exact List.mem_append.mpr (Or.inl (ih h))
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr (of_decide_eq_true h).symm))

include M in
theorem no_reduction (hr : Respects o) (hl : Least o y) :
    fixers o (o.col y) &&& lower o (o.block (o.inv y)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hbits
  obtain ⟨hf,hu⟩ := Bool.and_eq_true_iff.mp hbits
  obtain ⟨hi,he⟩ := List.mem_filter.mp (bit_mem hf)
  have := List.mem_range.mp hi
  have hs : 2*i < signs k := by unfold signs; rw [pow_succ]; omega
  have h := (M.flip_col (2*i) y).symm.trans (eq_of_beq he)
  have hd := of_decide_eq_true (List.mem_filter.mp (bit_mem hu)).2
  rw [hr,← flip_inv M hs] at hd
  exact hd.not_ge (hl _ hs h)

theorem least_inverse (hv : all (good o ps radius) (count k q) = true)
    (hb : target ≤ M.len b) (hn : ¬Seen M f b) :
    ∃ y : E, target ≤ M.len y ∧ ¬Seen M f y ∧
      o.normal (o.col y) = o.col y ∧ Minimal o ps y ∧ Least o y := by
  classical
  let score (x : E) := (get ps (o.col x)).score
  have ex : ∃ t, ∃ x, M.len x = M.len b ∧ ¬Seen M f x ∧ score x = t :=
    ⟨_,b,rfl,hn,rfl⟩
  obtain ⟨x,hx,hxn,hp⟩ := Nat.find_spec ex
  obtain ⟨_,_,hs,hu,s,hs',he⟩ := good_spec (all_spec hv _ (M.col_lt x))
  have he' : o.col (o.flip s x) = o.normal (o.col x) := (M.flip_col s x).symm.trans he
  have ex' : ∃ r, ∃ y, M.len y = M.len b ∧ ¬Seen M f y ∧ score y = Nat.find ex ∧
      o.normal (o.col y) = o.col y ∧ o.block (o.inv y) = r := by
    refine ⟨_,o.flip s x,(M.len_flip s hs' x).trans hx,fun h => hxn (seen_flip M hs' h),
      ?_,?_,rfl⟩
    · unfold score; rw [he', ← hs]; exact hp
    · rw [he',hu]
  obtain ⟨y,hy,hyn,hy',hnorm,hr⟩ := Nat.find_spec ex'
  have best (z : E) (h : M.len z = M.len y) (hnz : ¬Seen M f z) :
      score y ≤ score z := by
    rw [hy']
    exact Nat.find_min' ex ⟨z,h.trans hy,hnz,rfl⟩
  refine ⟨y,?_,hyn,hnorm,⟨?_,?_,?_⟩,?_⟩
  · rwa [hy]
  · exact best _ (M.len_inv y) (fun h => hyn (seen_inv M h))
  · exact best _ (M.len_mirror y) (fun h => hyn (seen_mirror M h))
  · exact best _ ((M.len_mirror _).trans (M.len_inv y))
      (fun h => hyn (seen_inv M (seen_mirror M h)))
  intro i hi he
  rw [hr]
  refine Nat.find_min' ex' ⟨o.flip i y,(M.len_flip i hi y).trans hy,
    fun h => hyn (seen_flip M hi h),?_,?_,rfl⟩
  · unfold score; rw [he]; exact hy'
  · rwa [he]

end UnitriangularModularDiameter.Exact.Frames.Relay.Alternates
