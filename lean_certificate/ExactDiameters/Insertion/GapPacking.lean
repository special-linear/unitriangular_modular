module

public import ExactDiameters.GapData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Digits and the middle coefficient of a packed product -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

abbrev Five := Fin 5 → ℕ

def expand (a : Five) : ℕ :=
  a 0+2048*(a 1+2048*(a 2+2048*(a 3+2048*a 4)))

theorem bundle_nat {a : Five} (ha : ∀ i, a i < 2048) : (bundle a).toNat = expand a := by
  change expand a % 2^64 = expand a
  apply Nat.mod_eq_of_lt
  unfold expand
  have := ha 0
  have := ha 1
  have := ha 2
  have := ha 3
  have := ha 4
  omega

theorem bundle_add (a b : Five) : bundle a + bundle b = bundle (a+b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]
  change ((expand a % 2^64)+(expand b % 2^64)) % 2^64 = expand (a+b) % 2^64
  rw [← Nat.add_mod]
  congr 1
  simp only [expand, Pi.add_apply]
  ring

theorem lane_proj {a : Five} (ha : ∀ i, a i < 2048) (i : Fin 5) :
    lane (bundle a) (11*i.val).toUInt64 = a i := by
  rw [lane, UInt64.toNat_and, UInt64.toNat_shiftRight, bundle_nat ha,
    show (2047 : UInt64).toNat = 2^11-1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  unfold expand
  have := ha 0
  have := ha 1
  have := ha 2
  have := ha 3
  have := ha 4
  fin_cases i
  · change _ / 1 % 2048 = a 0
    omega
  · change _ / 2048 % 2048 = a 1
    omega
  · change _ / 4194304 % 2048 = a 2
    omega
  · change _ / 8589934592 % 2048 = a 3
    omega
  · change _ / 17592186044416 % 2048 = a 4
    omega

theorem reduce_bundle (m : ℕ) {a : Five} (ha : ∀ i, a i < 2048) :
    reduce m (bundle a) = bundle (fun i => a i % m) := by
  unfold reduce bundle
  congr 1
  · exact congrArg (· % m) (lane_proj ha 0)
  · exact congrArg (· % m) (lane_proj ha 1)
  · exact congrArg (· % m) (lane_proj ha 2)
  · exact congrArg (· % m) (lane_proj ha 3)
  · exact congrArg (· % m) (lane_proj ha 4)

def dot (a b : Five) := a 0*b 4+a 1*b 3+a 2*b 2+a 3*b 1+a 4*b 0

def low (a b : Five) := a 0*b 0 +
  2048*((a 0*b 1+a 1*b 0)+2048*((a 0*b 2+a 1*b 1+a 2*b 0)+
  2048*(a 0*b 3+a 1*b 2+a 2*b 1+a 3*b 0)))

def high (a b : Five) :=
  (a 1*b 4+a 2*b 3+a 3*b 2+a 4*b 1)+2048*((a 2*b 4+a 3*b 3+a 4*b 2)+
  2048*((a 3*b 4+a 4*b 3)+2048*(a 4*b 4)))

private theorem split_product (a b : Five) :
    expand a * expand b = low a b + 2^44*dot a b + 2^55*high a b := by
  unfold expand low high dot
  ring

theorem dot_bound {a b : Five} (ha : ∀ i, a i ≤ 19) (hb : ∀ i, b i ≤ 19) :
    dot a b < 2048 := by
  unfold dot
  have := Nat.mul_le_mul (ha 0) (hb 4)
  have := Nat.mul_le_mul (ha 1) (hb 3)
  have := Nat.mul_le_mul (ha 2) (hb 2)
  have := Nat.mul_le_mul (ha 3) (hb 1)
  have := Nat.mul_le_mul (ha 4) (hb 0)
  omega

private theorem low_bound {a b : Five} (ha : ∀ i, a i ≤ 19) (hb : ∀ i, b i ≤ 19) :
    low a b < 2^44 := by
  unfold low
  have := Nat.mul_le_mul (ha 0) (hb 0)
  have := Nat.mul_le_mul (ha 0) (hb 1)
  have := Nat.mul_le_mul (ha 0) (hb 2)
  have := Nat.mul_le_mul (ha 0) (hb 3)
  have := Nat.mul_le_mul (ha 1) (hb 0)
  have := Nat.mul_le_mul (ha 1) (hb 1)
  have := Nat.mul_le_mul (ha 1) (hb 2)
  have := Nat.mul_le_mul (ha 2) (hb 0)
  have := Nat.mul_le_mul (ha 2) (hb 1)
  have := Nat.mul_le_mul (ha 3) (hb 0)
  omega

theorem center_eq {a b : Five} (ha : ∀ i, a i ≤ 19) (hb : ∀ i, b i ≤ 19) :
    (center (bundle a) (bundle b)).toNat = dot a b := by
  rw [center, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_mul,
    show (2047 : UInt64).toNat = 2^11-1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,
    bundle_nat (fun i => Nat.lt_of_le_of_lt (ha i) (by decide)),
    bundle_nat (fun i => Nat.lt_of_le_of_lt (hb i) (by decide)), split_product]
  have hl := low_bound ha hb
  have hd := dot_bound ha hb
  change (_ % 2^64 / 2^44) % 2^11 = _
  omega

end UnitriangularModularDiameter.Exact.GapSearch
