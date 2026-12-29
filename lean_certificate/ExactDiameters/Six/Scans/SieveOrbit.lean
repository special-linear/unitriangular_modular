module

public import SixSieve
public import ExactDiameters.Six.Chart.FoldedCover

/-! # Further sign reductions with the last column fixed -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Sieve

set_option autoImplicit false

open Bits

variable {q target radius : ℕ} {ps : Plans q} {b y : E q} {p : Lift q} {keys : List ℕ}

theorem inv_flip (s : ℕ) (hs : s < 32) (b : E q) : inv (flip s b) = flip s (inv b) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
  apply matrix_injective
  rw [decode_inv, matrix_flip s hs, decode_inv]
  exact signed_inv _ (matrix_flip s hs b)

theorem same_column (s : ℕ) (h : col b = col y) : col (flip s b) = col (flip s y) := by
  simp only [col,push_inj] at h
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := h
  simp only [col,flip,h0,h1,h2,h3,h4]

def indexPair (y : E q) := block (inv y) * width q + row (inv y)

def Reduced (y : E q) : Prop :=
  ∀ s < 32, col (flip s y) = col y → indexPair y ≤ indexPair (flip s y)

theorem pick (hv : every (good ps radius) (count q) = true)
    (hb : High target (decode b)) (hn : ¬Named keys b) :
    ∃ y : E q, High target (decode y) ∧ ¬Named keys y ∧
      normal q (col y) = col y ∧ Minimal ps y ∧ Reduced y := by
  classical
  let score (x : E q) := (get ps (col x)).score
  have ex : ∃ t, ∃ x, len x = len b ∧ ¬Named keys x ∧ score x = t :=
    ⟨_,b,rfl,hn,rfl⟩
  obtain ⟨x,hx,hxn,hp⟩ := Nat.find_spec ex
  obtain ⟨_,_,_,hs,hu,s,hs',he⟩ := good_spec (every_spec hv _ (col_lt x))
  have he' : col (flip s x) = normal q (col x) := by
    conv at he => lhs; simp only [col, flip, column, head_push, drop_push]
    exact he
  have ex' : ∃ i, ∃ y, len y = len b ∧ ¬Named keys y ∧ col y = normal q (col x) ∧ indexPair y = i :=
    ⟨_,flip s x,(len_flip s hs' x).trans hx,fun h => hxn (named_flip hs' h),he',rfl⟩
  obtain ⟨y,hy,hyn,hc,hi⟩ := Nat.find_spec ex'
  have hy' : score y = Nat.find ex := by
    unfold score; rw [hc, ← hs]; exact hp
  have best (z : E q) (h : len z = len y) (hnz : ¬Named keys z) : score y ≤ score z := by
    rw [hy']
    exact Nat.find_min' ex ⟨z,h.trans hy,hnz,rfl⟩
  refine ⟨y,?_,hyn,?_,⟨?_,?_,?_⟩,?_⟩
  · unfold len at hy
    rwa [High,hy]
  · rw [hc, hu]
  · exact best _ (len_inv y) (fun h => hyn (named_inv h))
  · exact best _ (len_mirror y) (fun h => hyn (named_mirror h))
  · exact best _ ((len_mirror _).trans (len_inv y)) (fun h => hyn (named_inv (named_mirror h)))
  · intro j hj hcol
    rw [hi]
    exact Nat.find_min' ex' ⟨_,(len_flip j hj y).trans hy,fun h => hyn (named_flip hj h),
      hcol.trans hc,rfl⟩

theorem reduced_block (hr : Reduced y) {s : ℕ} (hs : s < 16)
    (he : col (flip (2*s) y) = col y) :
    block (inv y) ≤ orientBlock q (block (inv y)) s := by
  have h := hr (2*s) (by omega) he
  unfold indexPair at h
  rw [inv_flip _ (by omega)] at h
  have h' : block (flip (2*s) (inv y)) = orientBlock q (block (inv y)) s := by
    simp only [orientBlock, block, flip, join, head_push, drop_push]
  rw [h'] at h
  by_contra! hlt
  have hu := Nat.mul_le_mul_right (width q) hlt
  rw [Nat.succ_mul] at hu
  have := row_lt (flip (2*s) (inv y))
  omega

theorem reduced_first (hr : Reduced y)
    (hp : col p.build = col y) (he : mul p.build (inv b) = y) :
    firstSign p (row b) = true := by
  rw [firstSign, Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  by_cases hh : col (flip 1 p.build) = col p.build
  · right
    have hc : col (flip 1 y) = col y := (same_column 1 hp).symm.trans (hh.trans hp)
    have h := hr 1 (by decide) hc
    rw [indexPair,indexPair,inv_flip 1 (by decide),show block (flip 1 (inv y)) = block (inv y)
      by simp +decide [block,flip,sign]] at h
    have hu := Nat.le_of_add_le_add_left h
    rw [← he,inv_mul,inv_twice] at hu
    simpa only [row,flip,mul,join,head_push,drop_push] using hu
  · exact Or.inl hh

theorem disjoint {x y : Mask} (h : ∀ i < 64, hit x i = true → hit y i = true → False) :
    x &&& y = 0 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · change hit (x &&& y) i = hit 0 i
    rw [inter,Bits.zero]
    exact Bool.eq_false_iff.mpr (fun he => h i hi (Bool.and_eq_true_iff.mp he).1
      (Bool.and_eq_true_iff.mp he).2)
  · have aux (z : UInt64) : z.toNat.testBit i = false := by
      conv => lhs; rw [← Nat.mod_eq_of_lt z.toNat_lt, Nat.testBit_mod_two_pow]
      rw [decide_eq_false hi,Bool.false_and]
    rw [aux,aux]

theorem reduced_mask (hr : Reduced y) (hc : col p.build = col y) :
    free p &&& movesDown q (block (inv y)) = 0 := by
  apply disjoint
  intro i hi h₁ h₂
  rw [free,packed _ _ _ _ hi] at h₁
  rw [movesDown,packed _ _ _ _ hi] at h₂
  by_cases hl : i < 16
  · simp only [ite_eq_left hl,zero_add,beq_iff_eq,decide_eq_true_eq] at h₁ h₂
    exact (reduced_block hr hl ((same_column (2*i) hc).symm.trans (h₁.trans hc))).not_gt h₂
  · simp [hl] at h₁

end UnitriangularModularDiameter.Exact.FoldedSix.Sieve
