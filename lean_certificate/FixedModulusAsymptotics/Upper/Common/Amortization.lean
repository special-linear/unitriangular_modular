module

public import FixedModulusAsymptotics.Upper.Common.Summation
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


namespace Prices

/-- At each step we offer one or more bounds on the adjusted cost. The first
argument is the starting dimension of the batch. -/
abbrev Menu := ℝ → (ℕ → ℝ → Prop) → Prop

/-- An elimination tree, indexed by dimensions already removed and remaining
cost. The latter may include a potential. A leaf pays the residual diameter,
a linear cleanup charge and a bounded cost. Each move may incur an additional
ε n + K for conditioning, boundaries and other errors. -/
inductive Tree (m n k b : ℕ) (B K ε : ℝ) (menu : Menu) : ℕ → ℝ → Prop
  | stop {i x} (lo : k ≤ i) (hi : i ≤ b) (h : x ≤ D (n-i) m + B*n + K) :
    Tree m n k b B K ε menu i x
  | move {i x} (P : ℕ → ℝ → Prop) (options : menu n P)
    (y : ℕ → ℝ → ℝ)
    (price : ∀ d c, P d c → x ≤ y d c + c + ε*n + K)
    (next : ∀ d c, P d c → Tree m n k b B K ε menu (i+d) (y d c)) :
    Tree m n k b B K ε menu i x

/-- B may depend on the allowable error, but is independent of the requested
minimum batch length k. The maximum length b and the bounded costs may grow
with k. A zero-cost fallback covers an annihilating prefix combination. -/
def Available (m : ℕ) (menu : Menu) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ k : ℕ, 0 < k → ∃ (b : ℕ) (K : ℝ),
    0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      Tree m n k b B K ε (fun n P => menu n P ∨ P 1 0) 0 (D n m)

def Affordable (menu : Menu) (r : ℝ) : Prop :=
  ∀ (n : ℝ) (P : ℕ → ℝ → Prop), 0 ≤ n → menu n P →
    ∃ (d : ℕ) (c : ℝ), P d c ∧ 1 ≤ d ∧ c ≤ r*d*n

variable {m n k b i : ℕ} {B K ε x r : ℝ} {menu : Menu}

theorem Tree.sum (h : Tree m n k b B K ε menu i x) (hK : 0 ≤ K)
    (he : 0 ≤ ε) (hr : Affordable menu r) :
    ∃ d : ℕ, k ≤ i+d ∧ i+d ≤ b ∧
      x ≤ D (n-(i+d)) m + B*n + (r+ε)*d*n + (d+1:ℝ)*K := by
  induction h with
  | stop lo hi h =>
    exact ⟨0, by simpa, by simpa, by simpa using h⟩
  | @move i x P options y price _ ih =>
    obtain ⟨d,c,hp,hd,hc⟩ := hr _ _ (Nat.cast_nonneg n) options
    have hxy := price d c hp
    obtain ⟨j,hj,hb,hy⟩ := ih d c hp
    refine ⟨d+j, by rwa [← Nat.add_assoc], by rwa [← Nat.add_assoc], ?_⟩
    rw [← Nat.add_assoc i,Nat.cast_add]
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith [mul_nonneg (sub_nonneg.mpr hd') hK,
      mul_nonneg (sub_nonneg.mpr hd') (mul_nonneg he (Nat.cast_nonneg n))]

/-- Telescope the adjusted charges, then absorb the cleanup by
selecting the minimum length before fixing the prefix and constants. -/
theorem Available.upper (h : Available m menu) (hr : 0 ≤ r) (ha : Affordable menu r) :
    upperCoefficient m ≤ r / 2 := by
  apply upper_of_batches hr
  intro δ hδ
  obtain ⟨B,hB⟩ := h (δ/2) (by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (B/(δ/2)) 0)
  obtain ⟨hk',hk''⟩ := max_lt_iff.mp hk
  obtain ⟨b,K,hK,h⟩ := hB k (by exact_mod_cast hk'')
  refine ⟨b,((b:ℝ)+1)*K,?_⟩
  filter_upwards [h,eventually_gt_atTop b] with n hn hnb
  have ha' : Affordable (fun n P => menu n P ∨ P 1 0) r := by
    rintro n P hn (hp|hp)
    · exact ha n P hn hp
    exact ⟨1,0,hp,le_rfl,by positivity⟩
  obtain ⟨d,hkd,hdb,hs⟩ := hn.sum hK (by linarith) ha'
  simp only [zero_add] at hkd hdb hs
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hdb' : (d : ℝ) ≤ b := by exact_mod_cast hdb
  have hb : B ≤ (d:ℝ) * (δ/2) :=
    ((div_lt_iff₀ (by linarith : 0 < δ/2)).mp hk').le.trans
      (mul_le_mul_of_nonneg_right hkd' (by linarith))
  have hk0 : 0 < k := by exact_mod_cast hk''
  refine ⟨d,by omega,hdb,by omega,?_⟩
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hdb' hK]

end Prices

end UnitriangularModularDiameter.FixedModulus
