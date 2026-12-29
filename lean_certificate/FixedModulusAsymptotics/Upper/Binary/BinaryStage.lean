module

public import FixedModulusAsymptotics.Upper.Binary.BinaryRow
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

namespace Two


open Module

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 2
local notation "M" => (1 : SquareMatrix d 2)


variable {p c j i : Fin (d+1)}


theorem price_one : ∀ a : F, fee 1 1 a + wt a = 2 ∧ charge 1 a + wt a = 2 := by decide

theorem input_eq (g : G) (x : Data (Ioo c j)) (a : I) (ha : a < j) :
    flux g j (input g c j x) a a = embed _ x a := by
  let y := input g c j x
  have he : (matrix g).mulVec y a = embed _ x a := by
    have hh : y = C g⁻¹ j + (matrix g⁻¹).mulVec (embed _ x) := rfl
    rw [hh,Matrix.mulVec_add,Matrix.mulVec_mulVec]
    have he : matrix g * matrix g⁻¹ = M := by
      change matrix (g*g⁻¹) = _; rw [mul_inv_cancel]; rfl
    have hc : (matrix g).mulVec (C g⁻¹ j) a = M a j :=
      congrArg (fun A : SquareMatrix d 2 => A a j) he
    rw [he,Matrix.one_mulVec,Pi.add_apply,hc,Matrix.one_apply_ne ha.ne,zero_add]
  have hs : ∑ l ∈ Icc a j, matrix g a l * y l = embed _ x a := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) he
    intro l _ hl
    by_cases h : l < a
    · rw [matrix_of_lt _ h,zero_mul]
    have h' : j < l := by simp at hl; omega
    rw [show y l = 0 by simp [y,input,image_top _ _ _ h'.le,
      matrix_of_lt _ h'],mul_zero]
  have hj : y j = 1 := by simp [y,input,image_top _ _ _ le_rfl,matrix_diagonal]
  rw [show Icc a j = insert j (Ico a j) by ext; simp; omega,
    sum_insert (by simp),hj,mul_one] at hs
  exact hs

theorem acc (g : G) (j : I) (y : Row d) (e : Fin d) (h : e.succ ≤ j) :
    flux g j y e.castSucc = inc g e (flux g j y e.succ) (y e.castSucc) := by
  have he : e.succ.val = e.castSucc.val + 1 := rfl
  funext l
  rw [flux,inc,flux,show Ico e.castSucc j = insert e.castSucc (Ico e.succ j)
    by ext; simp; omega,sum_insert (by simp [Fin.lt_def])]
  ring

theorem last_flux (g : G) (j : I) (y : Row d) : flux g j y j = C g j := by
  funext a; simp [flux,C]

theorem scan (g : G) (k : ℕ) (hg : Head g p k) (hi : i ≤ p)
    (x : Data (Ioo c j)) (a : I) (ha : p < a) (hj : a ≤ j) :
    ∃ V z n, Stage g p a (flux g j (input g c j x) a) 1 V z n ∧
      win p a (matrix (g*V) i) = win p a (out g j i (input g c j x)) ∧
      win p a z = win p a (embed _ x) ∧
      n + amount (Ioo p a) (input g c j x) = k*budget 2 k + 2*(a.val-p.val-1) := by
  let y := input g c j x
  induction a using Fin.induction with
  | zero => simp at ha
  | succ e ih =>
    have he : e.succ.val = e.castSucc.val + 1 := rfl
    by_cases h : p < e.castSucc
    · obtain ⟨V,z,n,hs,hr,hz,hn⟩ := ih h (by omega)
      rw [acc _ _ _ _ hj] at hs
      obtain ⟨W,hw,he',hz'⟩ := extend hi h (by simp) hs 1
      refine ⟨_,_,_,hw,?_,?_,?_⟩
      · rw [he',hr,win_end _ _ h]
        simp only [out,acc _ _ _ e hj,inc,one_mul]
      · rw [hz',hz,win_end _ _ h]
        have hl := input_eq g x e.castSucc (by omega)
        rw [acc _ _ _ _ hj,inc,matrix_diagonal,mul_one] at hl
        rw [hl]
      unfold amount at *
      rw [show Ioo p e.succ = insert e.castSucc (Ioo p e.castSucc) by ext; simp; omega,
        sum_insert (by simp)]
      have := (price_one (input g c j x e.castSucc)).1
      omega
    have hc : Clean g p (flux g j y e.succ) := by
      intro l hl hh
      have hl' : l < e.succ := hl.trans_lt ha
      rw [flux,hh,Matrix.one_apply_ne (hl'.trans_le hj).ne,zero_add]
      exact sum_eq_zero fun b hb => by
        rw [Matrix.one_apply_ne (hl'.trans_le (mem_Ico.mp hb).1).ne,zero_mul]
    obtain ⟨V,z,hs⟩ := start g p e.succ k hg (by omega) 1 _ hc
    have hnil (f : Row d) : win p e.succ f = [] := List.length_eq_zero_iff.mp (by rw [win_length]; omega)
    have hnil' : Ioo p e.succ = ∅ := by ext; simp; omega
    exact ⟨_,_,_,hs,by simp only [hnil],by simp only [hnil],by simp only [amount,hnil',sum_empty]; omega⟩

theorem interior {x y : Row d} (he : win p j x = win p j y) {a : I}
    (ha : p < a) (hb : a < j) : x a = y a := by
  have hh := congrFun (List.ofFn_injective he) (⟨a.val-p.val-1,by omega⟩ : Fin (j.val-p.val-1))
  simpa only [show (⟨p.val+1+(a.val-p.val-1),by omega⟩ : I) = a by ext; simp; omega] using hh


/-- The zero mask needs no correction. An arbitrary mask pays on
the suffix alone, from the cut to the last column. -/
theorem correct {g V : G} {z : Row d} {n : ℕ} (x : Data (Ioo c j))
    (h : Stage g p j (C g j) 1 V z n) (hp : p ≤ c) (hj : c < j)
    (hz : win p j z = win p j (embed _ x)) (free : Bool) (hf : free → x = 0) :
    ∃ U l, Fixed (p.val+1) U ∧ Tail j.val U ∧ Cost U l ∧
      (∀ a, matrix U a j = M a j + if a < j then 1*z a else 0) ∧
      l + amount (Ioo c j) (embed _ x) ≤ if free then 0 else 2*(Ioo c j).card := by
  by_cases hh : free
  · have he := hf hh
    subst x
    refine ⟨1,0,fixedOne _,.one,trivialCost,?_,by simp [amount,wt]⟩
    intro a
    split
    next ha =>
      have he : z a = 0 := by
        by_cases h' : a ≤ p
        · exact h.pre a h'
        simpa using interior hz (lt_of_not_ge h') ha
      rw [he,mul_zero,add_zero]; rfl
    rw [add_zero]; rfl
  have hc : ∀ a ≤ c, z a = 0 := by
    intro a ha
    by_cases h' : a ≤ p
    · exact h.pre _ h'
    rw [interior hz (lt_of_not_ge h') (ha.trans_lt hj),embed_out _ (by simp; omega)]
  obtain ⟨U,hu,ht,hn,he⟩ := column_word c j hj z hc 1 1 (by simp)
  simp only [true_or,ite_true,add_zero] at hn
  refine ⟨_,_,fun a ha => hu a (by omega),ht,hn,he,?_⟩
  rw [ite_eq_right hh]
  have he' : ((win c j z).map (charge 1)).sum = ∑ a ∈ Ioo c j, charge 1 (z a) := by
    rw [← sum_win]; simp [win,List.map_ofFn,Function.comp_def]
  rw [he',amount,← sum_add_distrib,show 2*(Ioo c j).card = ∑ _ ∈ Ioo c j, 2 by simp [mul_comm]]
  apply le_of_eq
  apply sum_congr rfl
  intro a ha
  have := mem_Ioo.mp ha
  rw [← interior hz (a := a) (by omega) (by omega)]
  exact (price_one _).2


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
