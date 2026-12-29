module

public import ExactDiameters.Insertion.GapPacking
public import ExactDiameters.Insertion.GapGeneration

/-! # Relating the stored sums to genuine insertion records -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

open Insertion

variable {m r c d : ℕ} {w : Word 2} {right : Bool}
    {x y : Piece} {p t : Record m r}

/-- Before reduction each digit is at most 19 times the number of letters. -/
def Raw (m c : ℕ) (u : UInt64) (v : Fin 5 → ZMod m) : Prop :=
  ∃ a : Five, bundle a = u ∧ (∀ i, a i ≤ c*19) ∧ (∀ i, (a i : ZMod m) = v i)

theorem raw_zero (m : ℕ) : Raw m 0 0 0 :=
  ⟨0,rfl,by simp,by simp⟩

theorem raw_add {u v : UInt64} {a b : Fin 5 → ZMod m}
    (hu : Raw m c u a) (hv : Raw m d v b) : Raw m (c+d) (u+v) (a+b) := by
  obtain ⟨s,rfl,hs,hs'⟩ := hu
  obtain ⟨t,rfl,ht,ht'⟩ := hv
  refine ⟨s+t,(bundle_add s t).symm,?_,?_⟩
  · intro i
    rw [Pi.add_apply, add_mul]
    exact Nat.add_le_add (hs i) (ht i)
  · intro i
    simp [hs',ht']

theorem raw_single [NeZero m] (hm : m ≤ 20) (v : Fin 5 → ZMod m) :
    Raw m 1 (bundle (fun i => (v i).val)) v := by
  refine ⟨_,rfl,?_,fun i => ZMod.natCast_zmod_val (v i)⟩
  intro i
  have := ZMod.val_lt (v i)
  omega

theorem raw_reduce [NeZero m] {u : UInt64} {v : Fin 5 → ZMod m}
    (h : Raw m c u v) (hc : c ≤ 10) :
    reduce m u = bundle (fun i => (v i).val) := by
  obtain ⟨a,rfl,ha,he⟩ := h
  have hl (i) : a i < 2048 := by have := ha i; omega
  rw [reduce_bundle m hl]
  congr 1
  funext i
  rw [← he i, ZMod.val_natCast]

def Models (right : Bool) (x : Piece) (c : ℕ) (p : Record m r) : Prop :=
  p.cost ≤ c ∧ Raw m c x.side (triple right p.side) ∧
  Raw m c x.lo (feature right 0 p.vector) ∧ Raw m c x.hi (feature right 5 p.vector)

theorem triple_add (right : Bool) (a b : Side m) :
    triple right (a+b) = triple right a + triple right b := by
  funext i
  simp only [triple, Pi.add_apply]
  split
  · split <;> rfl
  · simp

theorem feature_add (right : Bool) (j : ℕ) (a b : Fin r → ZMod m) :
    feature right j (a+b) = feature right j a + feature right j b := by
  funext i
  simp only [feature, Pi.add_apply]
  split <;> simp

theorem models_add (hx : Models right x c p) (hy : Models right y d t) :
    Models right (combine x y) (c+d) (p.merge t) := by
  simp only [Models, Record.merge, combine, triple_add, feature_add]
  exact ⟨Nat.add_le_add hx.1 hy.1,raw_add hx.2.1 hy.2.1,
    raw_add hx.2.2.1 hy.2.2.1,raw_add hx.2.2.2 hy.2.2.2⟩

theorem models_empty (right : Bool) : Models right empty 0 (Record.empty m r) := by
  have ht : triple right (0 : Side m) = 0 := by
    funext i; simp [triple]
  have hv (k : ℕ) : feature right k (0 : Fin r → ZMod m) = 0 := by
    funext i; simp [feature]
  simp only [Models, empty, Record.empty, ht, hv]
  exact ⟨le_rfl,raw_zero _,raw_zero _,raw_zero _⟩

variable [NeZero m] {s : Features w m 3} {f : Features w m r}

theorem models_one (hm : m ≤ 20) (p : Record m r) (hc : p.cost ≤ 1) :
    Models right (encode right p.side p.vector) 1 p :=
  ⟨hc,raw_single hm _,raw_single hm _,raw_single hm _⟩

theorem made_record (hm : m ≤ 20) (hm' : 2 ≤ m) (h : Made (bases right s f) c x) :
    ∃ p, Record.Valid s f p ∧ Models right x c p := by
  have he : (1 : ZMod m).valMinAbs.natAbs = 1 := by
    have hh := ZMod.valMinAbs_natCast_of_le_half (n := m) (a := 1) (by omega)
    rw [Nat.cast_one] at hh
    rw [hh]; rfl
  induction h with
  | zero => exact ⟨_, .empty, models_empty _⟩
  | pos hx =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    refine ⟨_,.single i 1,?_⟩
    simpa only [Record.single, one_mul] using
      (models_one (right := right) hm (Record.single s f i 1) he.le)
  | neg hx =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    refine ⟨_,.single i (-1),?_⟩
    have he' : (Record.single s f i (-1)).cost ≤ 1 := by
      simp only [Record.single, ZMod.natAbs_valMinAbs_neg, he, le_refl]
    simpa only [Record.single, neg_one_mul, ← Pi.neg_def] using
      (models_one (right := right) hm (Record.single s f i (-1)) he')
  | add _ _ ih ih' =>
    obtain ⟨p,hp,hx⟩ := ih
    obtain ⟨t,ht,hy⟩ := ih'
    exact ⟨_,.merge hp ht,models_add hx hy⟩

end UnitriangularModularDiameter.Exact.GapSearch
