module

public import SixThin

/-! # Sharing the row masks across all columns of one cost -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables

set_option autoImplicit false

open Sieve Direct

variable {q : Nat}

/-- A record stores two row indices, a truth value and a reference to
a set of admissible rows. All four components are checked after packing. -/
@[inline] def encode (a b : Nat) (ok : Bool) (ref : Nat) :=
  let f : UInt64 := if ok then 1 else 0
  (a.toUInt64 ||| (b.toUInt64 <<< 16) ||| (f <<< 32) ||| (ref.toUInt64 <<< 33)).toNat

@[inline] def first (s : Nat) := (s.toUInt64 &&& 65535).toNat
@[inline] def second (s : Nat) := ((s.toUInt64 >>> 16) &&& 65535).toNat
@[inline] def permits (s : Nat) := ((s.toUInt64 >>> 32) &&& 1) != 0
@[inline] def reference (s : Nat) := (s.toUInt64 >>> 33).toNat

abbrev Codes (q : Nat) := Vector Nat (width q)

structure Data (q : Nat) where
  p : Lift q
  backwards : E q
  sym : Mask
  da : E q
  db : E q
  gates : Array (Gate q)
  codes : Codes q
  deriving Inhabited

def distinct (x : Choice q) := x.gate.toList.eraseDups.toArray

def codesFor (x : Choice q) (l : Array Mask) : Codes q :=
  Vector.ofFn fun i =>
    encode (atN x.alt1.effect i.val) (atN x.alt2.effect i.val) (atN x.forward i.val)
      (l.idxOf (atN x.gate i.val))

def verified (x : Choice q) (l : Array Mask) (ds : Codes q) :=
  every (fun i =>
    let s := atN ds i
    first s == atN x.alt1.effect i && second s == atN x.alt2.effect i &&
      permits s == atN x.forward i && decide (reference s < l.size) &&
        l[reference s]! == atN x.gate i) (width q)

def compress (x : Choice q) (l : Array Mask) (ds : Codes q) : Data q :=
  let f := maskRows x (firstMasks x)
  ⟨x.p, inv x.p.build, free x.p, x.alt1.delta, x.alt2.delta,
    l.map (fun j => Gate.mk j (f j)), ds⟩

def shrink (x : Choice q) :=
  let l := distinct x
  let ds := codesFor x l
  (ready x && verified x l ds, compress x l ds)

@[inline] def rowGate (x : Data q) (i : Nat) :=
  if i < width q then x.gates[reference (atN x.codes i)]! else default

@[inline] def accepts (x : Data q) (i : Nat) := permits (atN x.codes i)
@[inline] def rowA (x : Data q) (i : Nat) := first (atN x.codes i)
@[inline] def rowB (x : Data q) (i : Nat) := second (atN x.codes i)

@[inline] def rowOK (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Data q) (b : FixedBlock q) (r : Nat) : Bool :=
  decide (upper a (atRow c b.first (rowA x r)) < target-t) ||
    (let v := sumRow q add b.direction (atN rows r)
     !accepts x v || decide (upper a (atRow c b.second (rowB x r)) < target-t) ||
       Packed.finish ps c a keys target (assemble x.p.build back v))

def walk (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Data q) (b : FixedBlock q) (start : Nat) : Nat → Mask → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 ||
    (let i := select z
     rowOK ps c a keys target t add rows back x b (start+i) &&
       walk ps c a keys target t add rows back x b start n (z &&& ~~~((1 : Mask) <<< i.toUInt64)))

def sift (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (js : List Chunk)
    (middle back : E q) (down : Vector Mask (blocks q)) (x : Data q) : Bool :=
  let g := rowGate x (lastOf middle x.backwards)
  g.allowed == 0 || (x.sym &&& atN down (coreOf middle x.backwards)) != 0 ||
    (let b : FixedBlock q := ⟨rowOf x.p.build back, g.rows,
       address c (coreOf middle x.da), address c (coreOf middle x.db)⟩
     js.all fun j =>
       let z := j.bits &&& atN b.rows (j.start/64)
       z == 0 || walk ps c a keys target t add rows back x b j.start 64 z)

/-- The row of the triangular inverse is linear for a fixed inner block.
Tabulate the two halves separately and add their images. -/
def inverseRows (q h : Nat) (add : Adds) : Vector Nat (width q) :=
  let m := (q+1)^2
  let l := Vector.ofFn (n := m) fun i => inverseRow q h i.val
  let u := Vector.ofFn (n := m) fun i => inverseRow q h (m*i.val)
  Vector.ofFn fun i => sumRow q add (atN l (i.val%m)) (atN u (i.val/m))

/-- At the largest costs there are very few eligible columns. Check whether
any column can use this block before allocating its inverse row table. -/
@[inline] def vacant (middle : E q) (down : Vector Mask (blocks q)) (x : Data q) :=
  (rowGate x (lastOf middle x.backwards)).allowed == 0 ||
    (x.sym &&& atN down (coreOf middle x.backwards)) != 0

def inspect (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (xs : List (Data q))
    (activeBlock : Vector Bool c.reps.size) (down : Vector Mask (blocks q)) (h : Nat) : Bool :=
  !(atN activeBlock (address c h).id) ||
    (let b := join q h 0
     xs.all (vacant b down) ||
       (let js := Packed.active q c a target t h
        js.isEmpty ||
          (let rows := inverseRows q h add
           xs.all (sift ps c a keys target t add rows js b (inv b) down))))

def portion (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (down : Vector Mask (blocks q)) (target radius split t parts j : Nat) : Bool :=
  let rad := radii q radius
  let ys := (candidates ps t).filter fun v => v % parts == j
  let xs := ys.map (fun v => shrink (prepare ps rad v))
  xs.all Prod.fst &&
    (let f := inspect ps c a keys target t (adds q) (xs.map Prod.snd) (Packed.possible c a (target-t)) down
     Slices.all (fun i => f (permute q i)) 0 (blocks q) split)

def batch (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (down : Vector Mask (blocks q)) (target radius split : Nat) (b : Nat × Nat) :=
  decide (0 < b.2) && every (portion ps c a keys down target radius split b.1 b.2) b.2

@[noinline] def verify (q target radius split undo : Nat) (keys : List Nat)
    (ts : List (Nat × Nat)) (c : Chart) (z : ByteArray) : Bool :=
  let ps := plans q radius
  let down := Vector.ofFn (n := blocks q) fun h => movesDown q h.val
  let ks := directory q keys
  every (good ps radius) (count q) && permutes q undo && every (clears ps) (count q) &&
    ts.all (batch ps c z ks down target radius split)

@[noinline] def check (q cap target radius split undo : Nat) (keys : List Nat)
    (ts : List (Nat × Nat)) : Bool :=
  let c := chart q
  let (z,f) := Thin.generate q c
  Thin.validated q c z f cap &&
    verify q target radius split undo keys ts c (Thin.compactAt f z.size z)

end UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables
