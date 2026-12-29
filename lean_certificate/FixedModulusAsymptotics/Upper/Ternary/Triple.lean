module

public meta import FixedModulusAsymptotics.Upper.Common.Paired
public import FixedModulusAsymptotics.Upper.Common.Paired

/-! # Eight ternary controls and the preceding conflict test -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Ternary.Triple

set_option autoImplicit false

abbrev R := ZMod 3
abbrev Vec := R × R × R

/-- Coordinates relative to A−E, B₀−E and E. Projection reads the last entry. -/
def A : Vec := (1,0,1)
def B : Vec := (0,1,1)
def E : Vec := (0,0,1)

def f (w : Vec) := w.2.2
def point (p : ℕ) : Vec := (↑(p/10),↑(p%10),0)

def digits (n : ℕ) : Vec := (↑(n/100),↑(n/10%10),↑(n%10))

structure Control where
  col : Vec
  temp : Vec
  sweep : Vec
  projection : Vec
  base : ℕ
  outputs : Vec × Vec × Vec

def read (v a t p b x y z : ℕ) : Control :=
  ⟨digits v, digits a, digits t, digits p, b, point x, point y, point z⟩

def table : List Control := [
  read   2 222 222 222 2 11 21  0,
  read  11 221 221 221 2 11 21  0,
  read 101 111 111  11 2  2 20  0,
  read 102 122 222 222 1 22  2  0,
  read 111 111 221 201 1 22  2  0,
  read 201 111 211 211 2  1 22  0,
  read 212 212 222 222 0 20  1  2,
  read 221 211 221 221 1 20  1  1]

def output (y z : Vec) := z - f z • y
def nz (v : Vec) := v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0
instance (v : Vec) : Decidable (nz v) := by unfold nz; infer_instance

def mismatch (x y : R) : ℕ := if x = y then 0 else 1
def dist (v w : Vec) :=
  mismatch v.1 w.1 + mismatch v.2.1 w.2.1 + mismatch v.2.2 w.2.2

/-- Divide by multiplying, since every nonzero ternary scalar is self-inverse. -/
def valid (c : Control) : Bool :=
  let v := c.col
  let a := c.temp
  let t := c.sweep
  let h3 := E - v.2.2 • B
  let h2 := h3 - v.2.1 • B
  let h1 := h2 - v.1 • A
  let z1 := A + a.1 • h1
  let z2 := B + a.2.1 • h2
  let z3 := B + a.2.2 • h3
  let y := f h1 • h1
  let w1 := output y z1
  let y1 := y + t.1 • w1
  let w2 := output y1 z2
  let y2 := y1 + t.2.1 • w2
  let w3 := output y2 z3
  decide (nz a ∧ nz t ∧ f h1 ≠ 0 ∧ (f z1,f z2,f z3) = c.projection ∧
    (w1,w2,w3) = c.outputs ∧ y2 + t.2.2 • w3 = E ∧
    dist v a + dist c.projection t = c.base ∧
    (v ≠ digits 101 → f z1 = t.1))

theorem controls : table.all valid = true := by native_decide

/-- After fixing the last digit, the first two column entries have
the form X−aY−b and Y−l. -/
def cost (c : Control) (a b l : R) :=
  c.base + (if c.col.1 = a*c.col.2.1+b then 1 else 0) +
    (if c.col.2.1 = l then 1 else 0)

def last (k : R) : R := if k = 1 then 1 else 2

theorem unmatched : ∀ k a b l : R, last k + k ≠ 0 ∧
    table.any (fun c => decide (c.col.2.2 = last k ∧ cost c a b l ≤ 2 ∧
      c.projection.1 = c.sweep.1)) = true := by native_decide

/-- The affine span assertion tested against every nonconstant affine
functional. Either save a surcharge outright or keep the test nonzero. -/
theorem matched : ∀ k a b l p q r : R, p ≠ 0 ∨ q ≠ 0 →
    table.any (fun c => decide (c.col.2.2 = last k ∧
      (cost c a b l ≤ 1 ∨ (cost c a b l ≤ 2 ∧ p*c.col.1 + q*c.col.2.1 + r ≠ 0)))) =
        true := by native_decide

end UnitriangularModularDiameter.FixedModulus.Ternary.Triple
