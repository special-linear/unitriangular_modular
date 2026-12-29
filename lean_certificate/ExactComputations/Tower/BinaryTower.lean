module

public import BinaryGates

/-! # Binary coordinates with two full columns beyond the leading block -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- The first nine columns fit in eight bytes. The two remaining
columns use nine and ten bits respectively. -/
structure Wide where
  x : W
  v : W
  w : W
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

@[inline] def front (g : Wide) : Key := ⟨g.x,g.v⟩
@[inline] def above (b : Key) (w : W) : Wide := ⟨b.x,b.v,w⟩
@[inline] def last (g : Wide) := (g.w &&& 1023).toNat
@[inline] def cell (g : Wide) (i j : Nat) :=
  if j == 10 then bit g.w i else entry (front g) i j

@[inline] def dense11 (x : W) : Wide :=
  ⟨spread x ||| ((x >>> 28) <<< 56), (x >>> 36) &&& 511, (x >>> 45) &&& 1023⟩

@[inline] def pack11 (g : Wide) :=
  gather g.x ||| ((g.x >>> 56) <<< 28) ||| ((g.v &&& 511) <<< 36) ||| ((g.w &&& 1023) <<< 45)

@[inline] def parity11 (g : Wide) := shade (front g) ^^ bit g.w 9

@[inline] def mirror11 (g : Wide) : Wide :=
  let b := mirror (front g)
  ⟨((b.x &&& 0x007f7f7f7f7f7f7f) <<< 9) ||| flip ((g.w >>> 2) <<< 56),
    ((b.x >>> 56) <<< 1) ||| ((g.w >>> 1) &&& 1),
    ((b.v &&& 511) <<< 1) ||| (g.w &&& 1)⟩

@[inline] def inverse11 (g : Wide) : Wide :=
  let b := inverse (front g)
  above b (applyCol b.x g.w ^^^ (((0 : W) - ((g.w >>> 9) &&& 1)) &&& b.v &&& 511))

@[inline] def addRow (i : Nat) (w : W) :=
  w ^^^ (((w ||| 1024) >>> 1) &&& (1 <<< i.toUInt64))

@[inline] def move11 (g : Wide) (i : Fin 10) : Wide :=
  ⟨move9 i.val g.x,if i.val < 9 then moveCol i.val g.v else g.v, addRow i.val g.w⟩

abbrev Route := List (Fin 10)

def walk (g : Wide) (w : Route) := w.foldl move11 g

def descend (v : Nat) : Route :=
  let active := (List.finRange 10).filter fun i => v % (2^(i.val+1)) != 0
  (active.reverse.filter fun i => !v.testBit i.val) ++ active

def restrict (w : Route) : Path :=
  w.filterMap fun i => if h : i.val < 9 then some ⟨i.val,h⟩ else none

/-- Tabulate the action on the tenth column. The action on the
other columns is an affine sweep. -/
structure Map10 where
  block : Sweep
  col : Vector W 512
  deriving Inhabited

def compile10 (w : Route) : Map10 :=
  let u := restrict w
  ⟨compile u,Vector.ofFn fun i => (travel ⟨0,i.val.toUInt64⟩ u).v⟩

@[inline] def Map10.act (f : Map10) (b : Key) : Key :=
  ⟨f.block.act b.x, f.col.toArray[col10 b]!⟩

structure Plan where
  col : W
  cost : Nat
  up : Map10
  down : Map10
  deriving Inhabited

def build (v : Nat) : Plan :=
  let w := descend v
  ⟨v.toUInt64,w.length,compile10 w.reverse,compile10 w⟩

def table11 : Vector Plan 1024 := Vector.ofFn fun i => build i.val
@[inline] def at11 (g : Wide) := table11.toArray[last g]!
@[inline] def lift11 (s : Plan) (b : Key) := above (s.up.act b) s.col

def plansExact (v : Nat) : Bool :=
  let w := descend v
  exactOn (restrict w) && exactOn (restrict w.reverse) &&
    (walk ⟨0,0,v.toUInt64⟩ w).w == 0 &&
    (walk ⟨0,0,0⟩ w.reverse).w == v.toUInt64 && decide (w.length ≤ 19)

def checked : Bool := BinaryBall.every plansExact 1024

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
