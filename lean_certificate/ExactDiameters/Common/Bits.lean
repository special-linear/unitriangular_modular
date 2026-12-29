module

/-! # Bit sets of residues and row indices -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Bits

set_option autoImplicit false

def hit (x : UInt64) (i : Nat) := x.toNat.testBit i

variable {i j : Nat}

@[simp] theorem zero (i : Nat) : hit 0 i = false := by simp [hit]

@[simp] theorem inter (x y : UInt64) (i : Nat) :
    hit (x &&& y) i = (hit x i && hit y i) := by
  simp only [hit, UInt64.toNat_and, Nat.testBit_and]

@[simp] theorem union (x y : UInt64) (i : Nat) :
    hit (x ||| y) i = (hit x i || hit y i) := by
  simp only [hit, UInt64.toNat_or, Nat.testBit_or]

theorem compl (x : UInt64) (hi : i < 64) : hit (~~~x) i = (! hit x i) := by
  change (~~~x.toBitVec).getLsbD i = (!x.toBitVec.getLsbD i)
  rw [BitVec.getLsbD_not, decide_eq_true hi]
  rfl

theorem single (hi : i < 64) (hj : j < 64) :
    hit ((1 : UInt64) <<< j.toUInt64) i = decide (j = i) := by
  have he : j.toUInt64.toNat % 64 = j := by
    change (j % 2^64) % 64 = j
    rw [Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt hj]
  rw [hit, UInt64.toNat_shiftLeft, UInt64.toNat_one, he,
    Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem singleton_ne_zero {x : UInt64} (hi : i < 64) (hx : hit x i = true) :
    (x &&& ((1 : UInt64) <<< i.toUInt64)) ≠ 0 := by
  intro h
  have he := congrArg (fun z => hit z i) h
  simp [single hi hi,hx] at he

theorem ne_zero {x : UInt64} (h : hit x i = true) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem keep {x : UInt64} (hi : i < 64) (hj : j < 64) (h : hit x i = true) (hne : j ≠ i) :
    hit (x &&& ~~~((1 : UInt64) <<< j.toUInt64)) i = true := by
  rw [inter, h, compl _ hi, single hi hj, decide_eq_false hne]
  rfl

theorem cons (x : UInt64) (b : Bool) (hi : i < 64) :
    hit ((x <<< 1) ||| (if b then 1 else 0)) i = if i = 0 then b else hit x (i-1) := by
  rw [union, hit, UInt64.toNat_shiftLeft, UInt64.toNat_one, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]
  have h : hit 1 i = decide (0 = i) := by
    rw [hit, UInt64.toNat_one, show 1 = 2^0 by rfl, Nat.testBit_two_pow]
  cases i <;> cases b <;> simp [h] <;> rfl

end UnitriangularModularDiameter.Exact.Bits
