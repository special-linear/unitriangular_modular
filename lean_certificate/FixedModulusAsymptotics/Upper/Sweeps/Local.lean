module

public import FixedModulusAsymptotics.Upper.Sweeps.Interval
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Sweep

open Binary Finset

variable {d m : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)
local notation "R" => ZMod m

open scoped commutatorElement

def budget (m : ℕ) : ℕ → ℕ
  | 0 => m+4
  | n+1 => 2 * budget m n + (m+4)

variable [NeZero m]

theorem jump (i j : I) (h : i < j) (v : R) (k : ℕ) (hk : j.val ≤ i.val+k) :
    Cost (rootElement ⟨(i,j),h⟩ v) (budget m k) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    obtain ⟨l,rfl⟩ : ∃ l : Fin d, l.succ = j :=
      ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
    have hs : l.castSucc < l.succ := by simp [Fin.lt_def]
    by_cases he : i = l.castSucc
    · subst i
      have hh := costX (m := m) l (v.val : ℤ)
      unfold X generator at hh
      rw [← rootElement_one_zpow,Int.cast_natCast,ZMod.natCast_zmod_val] at hh
      apply hh.weaken
      simp only [budget,Int.natAbs_natCast]
      have h9 := v.val_lt
      omega
    have eq : l.succ.val = l.castSucc.val + 1 := rfl
    have he' : i < l.castSucc := by omega
    have hc := ih _ he' (by omega)
    have hg : Cost (generator m l) 1 := by simpa [X] using costX (m := m) l 1
    have hh := ((hc.mul hg).mul hc.inv).mul hg.inv
    have hx := rootElement_commutator he' hs v (1 : R)
    rw [commutatorElement_def,mul_one] at hx
    rw [← hx]
    exact hh.weaken (by rw [budget]; omega)

omit [NeZero m] in
theorem tail_jump (i j : I) (h : i < j) (v : R) {q : ℕ} (hj : j.val ≤ q) :
    Tail q (rootElement ⟨(i,j),h⟩ v) := by
  intro l hl
  funext b
  have he : l ≠ j := by omega
  change Matrix.transvection i j v b l = M b l
  simpa using Matrix.mul_transvection_apply_of_ne i j b l he v M

theorem combine (g : G) (i : I) (w : I → R) (s : Finset I) (k q : ℕ)
    (hs : ∀ j ∈ s, i < j ∧ j.val ≤ i.val+k ∧ j.val ≤ q) :
    ∃ A : G, Cost A (s.card * budget m k) ∧ Tail q A ∧
      (∀ j, matrix (A*g) i j = matrix g i j + ∑ l ∈ s, w l * matrix g l j) ∧
      ∀ l, l ≠ i → matrix (A*g) l = matrix g l := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa using (trivialCost (m := m) (d := d)),.one,by simp,by simp⟩
  | @insert l s hl ih =>
    obtain ⟨A,hc,ht,hv,hf⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨h,hh,hq⟩ := hs l (mem_insert_self ..)
    let X : G := rootElement ⟨(i,l),h⟩ (w l)
    refine ⟨X*A,(jump i l h (w l) k hh).mul hc |>.weaken (by
      rw [card_insert_of_notMem hl, Nat.add_mul,one_mul,add_comm]),(tail_jump _ _ _ _ hq).mul ht,?_,?_⟩
    · intro j
      rw [mul_assoc]
      change (Matrix.transvection i l (w l) * matrix (A*g)) i j = _
      rw [Matrix.transvection_mul_apply_same,hv,hf _ h.ne.symm,sum_insert hl]
      ring
    intro b hb
    funext j
    rw [mul_assoc]
    change (Matrix.transvection i l (w l) * matrix (A*g)) b j = _
    rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hb,hf _ hb]

theorem adjust (g : G) (i : I) (w : I → R) (s : Finset I) (k q : ℕ)
    (hs : ∀ j ∈ s, i < j ∧ j.val ≤ i.val+k ∧ j.val ≤ q) :
    ∃ A : G, Cost A (s.card * budget m k) ∧ Tail q A ∧
      (∀ j, matrix (g*A) i j = if j ∈ s then w j else matrix g i j) ∧
      ∀ l, l ≠ i → matrix g l = M l → matrix (g*A) l = M l := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa using (trivialCost (m := m) (d := d)),.one,by simp,by simp⟩
  | @insert l s hl ih =>
    obtain ⟨A,hc,ht,hv,hf⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨h,hh,hq⟩ := hs l (mem_insert_self ..)
    let z := w l - matrix (g*A) i l
    let X : G := rootElement ⟨(i,l),h⟩ z
    refine ⟨A*X,(hc.mul (jump i l h z k hh)).weaken (by
      rw [card_insert_of_notMem hl,Nat.add_mul,one_mul]),ht.mul (tail_jump _ _ _ _ hq),?_,?_⟩
    · intro j
      rw [← mul_assoc]
      change (matrix (g*A) * Matrix.transvection i l z) i j = _
      by_cases hj : j = l
      · subst j
        rw [Matrix.mul_transvection_apply_same,matrix_diagonal]
        simp [z]
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj,hv]
      simp [hj]
    intro b hb he
    funext j
    rw [← mul_assoc]
    change (matrix (g*A) * Matrix.transvection i l z) b j = _
    by_cases hj : j = l
    · subst j
      rw [Matrix.mul_transvection_apply_same,hf _ hb he,Matrix.one_apply_ne hb,mul_zero,add_zero]
    rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj,hf _ hb he]

/-- Back substitution on a column in a bounded interval. -/
theorem set_column (g : G) (j : I) (Y : I → R) (k : ℕ)
    (hy : ∀ l : I, l.val+k < j.val → Y l = 0 ∧ matrix g l = M l) :
    ∃ V : G, Cost V (k*budget m k) ∧ Tail j.val V ∧
      (∀ l, matrix (g*V) l j = matrix g l j + if l < j then Y l else 0) ∧
      ∀ l, l ≠ j → C (g*V) l = C g l := by
  let s := univ.filter (fun i : I => i < j ∧ j.val ≤ i.val+k)
  have size : s.card ≤ k := by
    have := card_le_card_of_injOn (fun i : I => j.val-i.val-1)
      (s := s) (t := range k)
      (by intro i hi; simp [s] at hi; apply mem_range.mpr; dsimp; omega)
      (by intro i hi b hb he; simp [s] at hi hb; dsimp at he; omega)
    simpa using this
  have aux (t : Finset I) (h : t ⊆ s) (low : ∀ i ∈ t, ∀ b ∈ s, b < i → b ∈ t) (f : I → R) (hf : ∀ i, i ∉ t → f i = 0) :
      ∃ V : G, Cost V (t.card*budget m k) ∧ Tail j.val V ∧
        (∀ l, matrix (g*V) l j = matrix g l j + f l) ∧
        ∀ l, l ≠ j → C (g*V) l = C g l := by
    induction t using Finset.strongInductionOn generalizing f with
    | _ t ih =>
      rcases t.eq_empty_or_nonempty with ht|ht
      · subst t
        exact ⟨1,by simpa using (trivialCost (m := m) (d := d)),.one,
          fun l => by simp [hf l (by simp)],fun _ _ => by simp⟩
      let i := t.max' ht
      have hi : i ∈ t := max'_mem _ _
      have hj := h hi
      simp only [s,mem_filter,mem_univ,true_and] at hj
      let f' (b : I) := f b - f i * matrix g b i
      -- A nonzero residual can occur at an earlier index. Keep all
      -- earlier positions of the interval available until they are used.
      obtain ⟨V,hc,ht',hv,ho⟩ := ih _ (erase_ssubset hi) ((erase_subset _ _).trans h)
        (by
          intro l hl b hb hbl
          obtain ⟨hne,hl⟩ := mem_erase.mp hl
          have hli : l ≤ i := le_max' _ _ hl
          exact mem_erase.mpr ⟨(hbl.trans_le hli).ne,low l hl b hb hbl⟩) f' (by
          intro b hb
          by_cases he : b = i
          · simp [he,f',matrix_diagonal]
          have hn : b ∉ t := fun hh => hb (mem_erase.mpr ⟨he,hh⟩)
          unfold f'
          rw [hf _ hn]
          rcases lt_or_gt_of_ne he with hl|hl
          · have hs : b ∉ s := fun hs => hn (low _ hi _ hs hl)
            simp [s,hl.trans hj.1] at hs
            rw [(hy b hs).2,Matrix.one_apply_ne he,mul_zero,sub_zero]
          rw [matrix_of_lt _ hl,mul_zero,sub_zero])
      let A : G := rootElement ⟨(i,j),hj.1⟩ (f i)
      refine ⟨V*A,(hc.mul (jump _ _ hj.1 (f i) _ hj.2)).weaken ?_,
        ht'.mul (tail_jump _ _ _ _ le_rfl),?_,?_⟩
      · rw [card_erase_of_mem hi,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (card_pos.mpr ht)]
      · intro l
        rw [← mul_assoc]
        change (matrix (g*V) * Matrix.transvection i j (f i)) l j = _
        rw [Matrix.mul_transvection_apply_same,hv]
        have he : matrix (g*V) l i = matrix g l i := congrFun (ho i hj.1.ne) l
        rw [he]; unfold f'; ring
      intro l hl
      rw [← mul_assoc,← ho l hl]
      funext b
      exact Matrix.mul_transvection_apply_of_ne i j b l hl (f i) (matrix (g*V))
  obtain ⟨V,hc,ht,hv,ho⟩ := aux s (by rfl) (fun _ _ _ hb _ => hb) (fun i => if i < j then Y i else 0) (by
    intro i hi
    simp [s] at hi
    split
    · rename_i h; exact (hy i (by have := hi h; omega)).1
    rfl)
  exact ⟨V,hc.weaken (Nat.mul_le_mul_right _ size),ht,hv,ho⟩

end Sweep

end UnitriangularModularDiameter.FixedModulus
