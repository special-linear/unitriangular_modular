module

public import FixedModulusAsymptotics.Summation
public import FixedModulusAsymptotics.Paths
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


namespace Radix

open Paths

abbrev R := ZMod 19

noncomputable def alpha : ℝ := 5157905671760816 / 19^12

/-- A digit schedule with the per-edge cap needed for the carry estimate. -/
inductive Capped : List ℕ → List R → ℕ → Prop
  | nil {S} : Capped S [] 0
  | cons {S T a l n xs} : l ≤ 9 → Flow 19 S T 0 a l → Capped T xs n →
      Capped S (a::xs) (l+n)

theorem Capped.chain {S xs n} (h : Capped S xs n) : Chain 19 1 S xs n := by
  induction h with
  | nil => exact .nil
  | cons _ hf _ ih => exact .cons (by rwa [one_mul]) ih

/-- P5 with the unit relabelings unfolded. Each residue occurs once,
so each positive magnitude occurs twice. -/
structure Graph where
  State : Type
  start : State
  family : Set (List ℕ)
  source : [1] ∈ family
  next : State → R → State
  price : State → R → ℕ
  profile : State → List ℕ → ℕ
  zero : ∀ S ∈ family, profile start S = 0
  bounded : ∀ s, profile s [1] ≤ 8
  step : ∀ s a S, S ∈ family → ∃ T ∈ family, ∃ l ≤ 9, Flow 19 S T 0 a l ∧
    l + profile s T ≤ price s a + profile (next s a) S

namespace Graph

variable (g : Graph)

def path : List R → g.State × ℕ
  | [] => (g.start,0)
  | a::xs => let (s,c) := path xs
             (g.next s a,g.price s a+c)

theorem schedule (xs : List R) (S) (hs : S ∈ g.family) :
    ∃ n, Capped S xs n ∧ n ≤ (g.path xs).2 + g.profile (g.path xs).1 S := by
  induction xs generalizing S with
  | nil => exact ⟨0,.nil,Nat.zero_le _⟩
  | cons a xs ih =>
    obtain ⟨T,ht,l,hl,hf,hb⟩ := g.step (g.path xs).1 a S hs
    obtain ⟨n,hn,hc⟩ := ih T ht
    refine ⟨_,.cons hl hf hn,?_⟩
    simp only [path]
    omega

/-- Unnormalized continuation cost, summed over all residue strings. -/
def W : ℕ → g.State → ℕ
  | 0, _ => 0
  | j+1, s => ∑ a : R, (19^j * g.price s a + W j (g.next s a))

def check : Prop := ∀ s, g.W 12 s ≤ 19 * g.W 11 s + 5157905671760816

theorem increment (hc : g.check) (j : ℕ) (s : g.State) :
    g.W (j+12) s ≤ 19*g.W (j+11) s + 19^j*5157905671760816 := by
  induction j generalizing s with
  | zero => simpa using hc s
  | succ j ih =>
    change g.W ((j+12)+1) s ≤ 19*g.W ((j+11)+1) s + _
    conv_lhs => rw [W]
    conv_rhs => lhs; rhs; rw [W]
    rw [Finset.mul_sum]
    have he : 19^(j+1)*5157905671760816 =
        ∑ _ : R, 19^j * (5157905671760816 : ℕ) := by
      simp [ZMod.card,pow_succ]; ring
    rw [he,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    rw [show j+12 = j+11+1 from rfl, pow_succ]
    linarith [ih (g.next s a)]

theorem growth (hc : g.check) (j : ℕ) :
    (g.W (j+11) g.start : ℝ) ≤
      19^(j+11) * (alpha*(j+11) + (g.W 11 g.start : ℝ)) := by
  induction j with
  | zero =>
    simp only [zero_add,Nat.cast_zero,alpha]
    linarith [Nat.cast_nonneg (α := ℝ) (g.W 11 g.start)]
  | succ j ih =>
    have hh := g.increment hc j g.start
    have hh' : (g.W (j+12) g.start : ℝ) ≤
        19*g.W (j+11) g.start + (19:ℝ)^j*5157905671760816 := by exact_mod_cast hh
    rw [Nat.cast_succ,show j+1+11 = j+12 from rfl,pow_add]
    rw [pow_add] at ih
    unfold alpha at ih ⊢
    linarith

theorem total (b : ℕ) (l : List R) :
    ∑ x : Fin b → R, (g.path ((List.ofFn x).reverse ++ l)).2 =
      g.W b (g.path l).1 + 19^b * (g.path l).2 := by
  induction b generalizing l with
  | zero => simp [W]
  | succ b ih =>
    rw [← (Fin.consEquiv (n := b) fun _ => R).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
      List.reverse_cons,List.append_assoc,List.singleton_append,ih]
    conv_rhs => lhs; rw [W]
    have he : 19^(b+1)*(g.path l).2 = ∑ _ : R, 19^b*(g.path l).2 := by
      simp [ZMod.card,pow_succ]; ring
    rw [he,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [path]
    ring

end Graph

/-- Uniform residues allow reversal of the order of the coordinates. -/
def DigitPrice (r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ b : ℕ, 11 ≤ b → ∃ cost : (Fin b → R) → ℕ,
    (∀ x, Capped [1] (List.ofFn x).reverse (cost x)) ∧
    ∑ x, (cost x : ℝ) ≤ 19^b * (r*b+K)

theorem Graph.mean (g : Graph) (hc : g.check) : DigitPrice alpha := by
  refine ⟨g.W 11 g.start + (8:ℝ),?_⟩
  intro b hb
  choose cost hn hp using fun x : Fin b → R => g.schedule (List.ofFn x).reverse [1] g.source
  refine ⟨cost,hn,?_⟩
  have hh : ∑ x, cost x ≤ g.W b g.start + 19^b*8 := by
    have ht := g.total b []
    simp [path] at ht
    calc
      _ ≤ ∑ x, ((g.path (List.ofFn x).reverse).2 + 8) :=
        Finset.sum_le_sum fun x _ => (hp x).trans (Nat.add_le_add_left (g.bounded _) _)
      _ = _ := by rw [Finset.sum_add_distrib,ht]; simp [ZMod.card]
  have hc' : ∑ x, (cost x : ℝ) ≤ (g.W b g.start : ℝ) + 19^b*8 := by exact_mod_cast hh
  refine hc'.trans ?_
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hb
  push_cast
  linarith [g.growth hc j]

/-- P5 finite profiles and the twelfth increment. -/
theorem profiles : ∃ g : Graph, g.check := by
  sorry

/-- R1–R5. After choosing the block sizes, for each fixed modulus
the final partial block contributes only an additive constant. -/
theorem lift {r : ℝ} (hr : 0 ≤ r) (hd : DigitPrice r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      D n m ≤ D (n-1) m + (r+ε) * Nat.log 19 m * n + K := by
  sorry

theorem upper {r : ℝ} (hr : 0 ≤ r) (hd : DigitPrice r) :
    limsup (fun m : ℕ => upperCoefficient m / Real.log m) atTop ≤
      r / Real.log 19 / 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 19)
  apply upper_of_lift (div_nonneg hr hp.le)
  intro ε he
  filter_upwards [lift hr hd (ε * Real.log 19) (by positivity),eventually_ge_atTop 2]
    with m hm hm'
  obtain ⟨K,hK⟩ := hm
  refine ⟨1,K,?_⟩
  have hl : (Nat.log 19 m:ℝ)*Real.log 19 ≤ Real.log m := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 19 (by omega : m ≠ 0)
  filter_upwards [hK,eventually_ge_atTop 2] with n hn hn'
  refine ⟨1,le_rfl,le_rfl,hn',hn.trans ?_⟩
  simp only [Nat.cast_one,mul_one]
  apply add_le_add_left
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = (r/Real.log 19 + ε) * ((Nat.log 19 m:ℝ)*Real.log 19) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Radix

end UnitriangularModularDiameter.FixedModulus
