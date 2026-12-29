module

public import BinaryWindow

/-! # Compiling binary sweeps into shifts within each byte

Each upper triangular row operation is affine on the packed entries. The
constant term and seven masked shifts suffice. A second check compares
the compiled map with the actual path on zero and every basis vector. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

structure Sweep where
  z : W
  m1 : W
  m2 : W
  m3 : W
  m4 : W
  m5 : W
  m6 : W
  m7 : W
  deriving Inhabited

@[inline] def Sweep.act (s : Sweep) (x : W) : W :=
  x ^^^ s.z ^^^ ((x >>> 1) &&& s.m1) ^^^ ((x >>> 2) &&& s.m2) ^^^
    ((x >>> 3) &&& s.m3) ^^^ ((x >>> 4) &&& s.m4) ^^^ ((x >>> 5) &&& s.m5) ^^^
    ((x >>> 6) &&& s.m6) ^^^ ((x >>> 7) &&& s.m7)

def mask (w : Path) (z : W) (r : Nat) : W :=
  ((List.range (8-r)).map (fun i =>
    (run (units <<< (i+r).toUInt64) w ^^^ z) &&& (units <<< i.toUInt64))).foldl (· ||| ·) 0

def compile (w : Path) : Sweep :=
  let z := run 0 w
  ⟨z,mask w z 1,mask w z 2,mask w z 3,mask w z 4,mask w z 5,mask w z 6,mask w z 7⟩

def exactOn (w : Path) : Bool :=
  let s := compile w
  s.act 0 == run 0 w && (List.finRange 64).all fun i =>
    let x : W := 1 <<< i.val.toUInt64
    s.act x == run x w

def correct (n v : Nat) : Bool :=
  let p := prepare n v
  exactOn p.down && exactOn p.up &&
    (n != 9 || (travel (embed 0) p.up).v == p.col)

structure Guide where
  cost : Nat
  col : W
  down : Sweep
  up : Sweep
  deriving Inhabited

def guide (n v : Nat) : Guide :=
  let p := prepare n v
  ⟨p.cost,p.col,compile p.down,compile p.up⟩

def table9 : Vector Guide 256 := Vector.ofFn fun i => guide 8 i.val
def table10 : Vector Guide 512 := Vector.ofFn fun i => guide 9 i.val

@[inline] def at9 (x : W) := table9.toArray[col9 x]!
@[inline] def at10 (g : Key) := table10.toArray[col10 g]!

@[inline] def lift (s : Guide) (x : W) : Key := ⟨s.up.act x,s.col⟩

end UnitriangularModularDiameter.Exact.DoubleSweep
