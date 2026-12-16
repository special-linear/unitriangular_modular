module

public import FixedModulusDiameter.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

public import Mathlib.Data.List.Shortlex
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Choose

/-! # Weights of admissible words (§3, Lemma 13) -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {d n m : ℕ}

/-- Among words with the same value, minimize length first and then the list
of colors in lexicographic order. All ties in the signs are admissible. -/
def Admissible (m : ℕ) (w : Word d) : Prop :=
  ∀ v : Word d, v.eval m = w.eval m →
    w.length ≤ v.length ∧ (w.length = v.length → w.map Prod.fst ≤ v.map Prod.fst)

/-- The set Wᵢ of nonempty admissible words starting with color i and
using only colors at most i. Lean color i has paper index i.val + 1. -/
def W (m : ℕ) (i : Fin d) : Set (Word d) :=
  {w | Admissible m w ∧ w.head?.map Prod.fst = some i ∧ w.SupportedOn (Finset.Iic i)}

/-- The same R bounds the total weight of Wᵢ for every i. Using `HasSum`
includes convergence in the assertion about the sum. -/
def WeightBound (n m : ℕ) (t R : ℝ) : Prop :=
  ∀ i : Fin (n - 1), ∃ r : ℝ, HasSum (fun w : W m i => t ^ w.val.length) r ∧ r ≤ R

private theorem group_card (hm : 2 ≤ m) :
    Nat.card (Unitriangular d m) = m ^ (d + 1).choose 2 := by
  have h := heightSubgroup_card (d := d) (m := m) 1 (by omega)
  rw [heightSubgroup_one, Nat.card_congr Subgroup.topEquiv.toEquiv] at h
  have e : Roots d 1 ≃ Root d :=
    Equiv.subtypeUnivEquiv fun r => by
      have := Fin.lt_def.mp r.property
      change 1 ≤ r.val.2.val - r.val.1.val
      omega
  rw [Nat.card_congr e] at h
  have hr : Nat.card (Root d) = (d + 1).choose 2 := by
    unfold Root
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.univ_product_univ,
      Finset.card_product_filter_lt]
    simp
  rwa [hr] at h

theorem admissible_iff (w : Word d) :
    Admissible m w ↔ ∀ v : Word d, v.eval m = w.eval m →
      ¬ List.Shortlex (· < ·) (v.map Prod.fst) (w.map Prod.fst) := by
  simp only [Admissible, List.shortlex_def, List.length_map, not_or, not_lt, not_and]
  constructor
  · intro h v hv
    exact ⟨(h v hv).1, fun he => not_lt_of_ge ((h v hv).2 he.symm)⟩
  · intro h v hv
    exact ⟨(h v hv).1, fun he => le_of_not_gt ((h v hv).2 he.symm)⟩

theorem Admissible.append {u v : Word d} (h : Admissible m (u ++ v)) :
    Admissible m u ∧ Admissible m v := by
  rw [admissible_iff] at h
  constructor
  · rw [admissible_iff]
    intro w he hw
    apply h (w ++ v) (by rw [Word.eval_append, Word.eval_append, he])
    rw [List.map_append, List.map_append]
    rcases List.shortlex_def.mp hw with hl | ⟨hl, he⟩
    · exact List.Shortlex.of_length_lt (by simp only [List.length_append]; omega)
    exact List.Shortlex.of_lex (by simp only [List.length_append, hl])
      ((List.append_right_lt_iff_of_length_eq _ hl).mpr he)
  · rw [admissible_iff]
    intro w he hw
    apply h (u ++ w) (by rw [Word.eval_append, Word.eval_append, he])
    rw [List.map_append, List.map_append]
    exact hw.append_left _

private theorem representative (g : Unitriangular d m) (k : ℕ)
    (hk : (cayleyGraph d m).edist 1 g ≤ (k : ℕ∞)) :
    ∃ w : Word d, w.eval m = g ∧ Admissible m w ∧ w.length ≤ k := by
  obtain ⟨v, hv, hl⟩ := (edist_le_iff_exists_word g k).mp hk
  have wf := InvImage.wf (fun w : Word d => w.map Prod.fst)
    (List.Shortlex.wf wellFounded_lt)
  obtain ⟨w, hw, hmin⟩ := wf.has_min {w | w.eval m = g} ⟨v, hv⟩
  change w.eval m = g at hw
  have ha : Admissible m w :=
    (admissible_iff w).mpr fun z hz => hmin z (hz.trans hw)
  exact ⟨w, hw, ha, (ha v (hv.trans hw.symm)).1.trans hl⟩

private theorem weight_optional (i : Fin d) (s : Finset (Word d)) {t r : ℝ} (ht : 0 < t)
    (hs : ∀ w ∈ s, w = [] ∨ w ∈ W m i)
    (hr : HasSum (fun w : W m i => t ^ w.val.length) r) :
    ∑ w ∈ s, t ^ w.length ≤ 1 + r := by
  classical
  let e : ↥(s.erase []) → W m i := fun w =>
    ⟨w.val, (hs w.val (Finset.mem_erase.mp w.property).2).resolve_left
      (Finset.mem_erase.mp w.property).1⟩
  have h := hr.summable.sum_le_tsum ((s.erase []).attach.image e)
    (fun _ _ => by positivity)
  rw [hr.tsum_eq, Finset.sum_image (show Function.Injective e from
    fun _ _ he => Subtype.ext (congrArg (fun z : W m i => z.val) he)).injOn] at h
  change ∑ w ∈ (s.erase []).attach, t ^ w.val.length ≤ r at h
  rw [Finset.sum_attach _ (fun w : Word d => t ^ w.length)] at h
  by_cases h0 : [] ∈ s
  · rw [← Finset.add_sum_erase s _ h0]
    simpa using add_le_add_right h (1 : ℝ)
  · rw [Finset.erase_eq_of_notMem h0] at h
    linarith

theorem split_record (i : Fin d) (w : Word d)
    (hw : ∀ a ∈ w, a.1 ≤ i) :
    ∃ u v : Word d, u ++ v = w ∧ (∀ a ∈ u, a.1 < i) ∧
      (v = [] ∨ v.head?.map Prod.fst = some i) := by
  induction w with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons a w ih =>
    rcases (hw a (by simp)).eq_or_lt with he | hl
    · exact ⟨[], a :: w, rfl, by simp, Or.inr (by simp [he])⟩
    obtain ⟨u,v,hu,hv,hh⟩ := ih (fun b hb => hw b (by simp [hb]))
    exact ⟨a :: u, v, by simp [hu], by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hl
      exact hv b hb, hh⟩

/-- Split at the first occurrence of the largest allowed color. -/
private theorem weight_records {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (h : ∀ i : Fin d, ∃ r : ℝ, HasSum (fun w : W m i => t ^ w.val.length) r ∧ r ≤ R)
    (k : ℕ) (hk : k ≤ d) (s : Finset (Word d))
    (hs : ∀ w ∈ s, Admissible m w ∧ ∀ a ∈ w, a.1.val < k) :
    ∑ w ∈ s, t ^ w.length ≤ (1 + R) ^ k := by
  classical
  induction k generalizing s with
  | zero =>
    have sub : s ⊆ {[]} := by
      intro w hw
      cases w with
      | nil => simp
      | cons a w => exact (Nat.not_lt_zero _ ((hs _ hw).2 a (by simp))).elim
    simpa using Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun w : Word d => t ^ w.length) sub (fun _ _ _ => by positivity)
  | succ k ih =>
    let i : Fin d := ⟨k, hk⟩
    have le (w) (hw : w ∈ s) (a) (ha : a ∈ w) : a.1 ≤ i :=
      Nat.le_of_lt_succ ((hs w hw).2 a ha)
    choose! u v spec using fun w hw => split_record i w (le w hw)
    have hu := ih (by omega) (s.image u) (by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
      have ha := (hs w hw).1
      rw [← (spec w hw).1] at ha
      exact ⟨ha.append.1, (spec w hw).2.1⟩)
    obtain ⟨r, hr, hrR⟩ := h i
    have hv := weight_optional i (s.image v) ht (m := m) (by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
      rcases (spec w hw).2.2 with he | he
      · exact Or.inl he
      have ha := (hs w hw).1
      rw [← (spec w hw).1] at ha
      refine Or.inr ⟨ha.append.2, he, fun a ha' => Finset.mem_Iic.mpr (le w hw a ?_)⟩
      rw [← (spec w hw).1]
      exact List.mem_append_right _ ha') hr
    calc
      _ ≤ ∑ z ∈ (s.image u) ×ˢ (s.image v), t ^ z.1.length * t ^ z.2.length := by
        apply Finset.sum_le_sum_of_injOn (fun w => (u w, v w))
        · intro a ha b hb he
          exact (spec a ha).1.symm.trans ((congrArg
            (fun z : Word d × Word d => z.1 ++ z.2) he).trans (spec b hb).1)
        · exact Finset.image_subset_iff.mpr fun w hw =>
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem u hw, Finset.mem_image_of_mem v hw⟩
        · intro w hw
          have hl := congrArg List.length (spec w hw).1
          rw [← hl, List.length_append, pow_add]
        · intros; positivity
      _ ≤ _ := by
        rw [Finset.sum_product, pow_succ]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_le_mul hu (hv.trans (by linarith)) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- Lemma 13. A uniform weight bound gives a logarithmic lower bound. -/
theorem lemma13 (hn : 2 ≤ n) (hm : 2 ≤ m) {t R : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hR : 0 < R) (h : WeightBound n m t R) :
    ((n.choose 2 : ℝ) * Real.log m - (n - 1 : ℝ) * Real.log (1 + R)) /
      Real.log (1 / t) ≤ D n m := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  unfold WeightBound at h
  rw [Nat.succ_sub_one] at h
  have hc := group_card (d := d) hm
  let : Finite (Unitriangular d m) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Unitriangular d m) by rw [hc]; positivity)).2
  let := Fintype.ofFinite (Unitriangular d m)
  let k := (diameter d m).toNat
  have hfin : diameter d m ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp cayleyGraph_connected
  choose w hw using fun g : Unitriangular d m => representative g k
    (SimpleGraph.edist_le_ediam.trans (ENat.natCast_toNat hfin).symm.le)
  have hi : Function.Injective w := fun a b he =>
    (hw a).1.symm.trans ((congrArg (fun z : Word d => z.eval m) he).trans (hw b).1)
  have hu := weight_records ht hR h d le_rfl (Finset.univ.image w) (by
    intro x hx
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hw g).2.1, fun a _ => a.1.isLt⟩)
  rw [Finset.sum_image hi.injOn] at hu
  have hprod : (m : ℝ) ^ (d + 1).choose 2 * t ^ k ≤ (1 + R) ^ d := by
    refine le_trans ?_ hu
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun g _ =>
      pow_le_pow_of_le_one ht.le ht1.le (hw g).2.2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      hc, Nat.cast_pow] at hl
    exact hl
  have hl := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  rw [div_le_iff₀ (Real.log_pos ((one_lt_div ht).mpr ht1)), one_div, Real.log_inv,
    D, Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  change _ ≤ (k : ℝ) * _
  linarith

theorem commute_far (i j : Fin d) (h : j.val + 1 < i.val) (x y : ℤ) :
    Commute (generator m i ^ x) (generator m j ^ y) := by
  apply Commute.zpow_zpow
  change generator m i * generator m j = generator m j * generator m i
  apply Subtype.ext
  apply Units.ext
  change Matrix.transvection i.castSucc i.succ (1 : ZMod m) *
      Matrix.transvection j.castSucc j.succ 1 =
    Matrix.transvection j.castSucc j.succ (1 : ZMod m) *
      Matrix.transvection i.castSucc i.succ 1
  have h₁ : i.succ ≠ j.castSucc := by simp [Fin.ext_iff]; omega
  have h₂ : j.succ ≠ i.castSucc := by simp [Fin.ext_iff]; omega
  have hab : Matrix.single i.castSucc i.succ (1 : ZMod m) *
      Matrix.single j.castSucc j.succ 1 = 0 :=
    Matrix.single_mul_single_of_ne (c := 1) i.castSucc i.succ j.castSucc h₁ 1
  have hba : Matrix.single j.castSucc j.succ (1 : ZMod m) *
      Matrix.single i.castSucc i.succ 1 = 0 :=
    Matrix.single_mul_single_of_ne (c := 1) j.castSucc j.succ i.castSucc h₂ 1
  simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hab, hba, add_zero]
  abel

theorem Admissible.descent {a b : Fin d × ℤˣ} {w : Word d}
    (h : Admissible m (a :: b :: w)) : a.1.val ≤ b.1.val + 1 := by
  by_contra! hh
  have hv : Word.eval (b :: a :: w) m = Word.eval (a :: b :: w) m := by
    simp only [Word.eval, List.map_cons, List.prod_cons, ← mul_assoc]
    rw [(commute_far a.1 b.1 hh _ _).eq]
  exact ((admissible_iff _).mp h _ hv)
    (List.Shortlex.of_lex (by simp) (List.Lex.rel (show b.1 < a.1 by omega)))

end UnitriangularModularDiameter.FixedModulus
