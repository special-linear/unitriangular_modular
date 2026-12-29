module

public import BinaryMasks

/-! # Boundary checks after the smaller column costs have been exhausted -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- The parity of the residual is fixed by the total cost of the outside words. -/
def judge10 (a : ByteArray) (f : Key → Bool) (k t depth : Nat) (ys : List Guide) (g : Key) :=
  decide (k%2 = 1) != shade g || promote10 a f ys k t depth g

def judge11 (a : ByteArray) (keys : List Nat) (t : Nat) (ys : List Plan) (g : Wide) :=
  !parity11 g || promote11 a keys ys t g

def end10 (a : ByteArray) (f : Key → Bool) (k t depth limit layers : Nat) :=
  let check := judge10 a f k t depth (first10 limit)
  exhaust false t layers fun h v r z => check (frame10 h v r z)

def end11 (a : ByteArray) (keys : List Nat) (t limit layers : Nat) :=
  let check := judge11 a keys t (first11 limit)
  exhaust true t layers fun h v r z => check (frame11 h v r z)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
