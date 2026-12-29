module

public import SixSieve

/-! # Short products in six rows with a fixed inner block

Column clearing depends only on the last column. Verify this effect once
for each column. The inner product and its row can then be read directly
from the two factors, with a single modular reduction in each entry. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Direct

set_option autoImplicit false

open Sieve

variable {q : Nat}

@[inline] def coreOf (b u : E q) : Nat :=
  pushDigit (head (q := q) (b.a12.val + u.a12.val))
    (pushDigit (head (q := q) (b.a13.val + u.a13.val + b.a12.val*u.a23.val))
    (pushDigit (head (q := q) (b.a23.val + u.a23.val))
    (pushDigit (head (q := q) (b.a14.val + u.a14.val + b.a12.val*u.a24.val + b.a13.val*u.a34.val))
    (pushDigit (head (q := q) (b.a24.val + u.a24.val + b.a23.val*u.a34.val))
    (pushDigit (head (q := q) (b.a34.val + u.a34.val)) 0)))))

@[inline] def rowOf (p u : E q) : Nat :=
  pushDigit (head (q := q) (p.a01.val + u.a01.val))
    (pushDigit (head (q := q) (p.a02.val + u.a02.val + p.a01.val*u.a12.val))
    (pushDigit (head (q := q) (p.a03.val + u.a03.val + p.a01.val*u.a13.val + p.a02.val*u.a23.val))
    (pushDigit (head (q := q) (p.a04.val + u.a04.val + p.a01.val*u.a14.val + p.a02.val*u.a24.val +
      p.a03.val*u.a34.val)) 0)))

@[inline] def lastOf (b u : E q) : Nat :=
  pushDigit (head (q := q) (u.a15.val + b.a12.val*u.a25.val + b.a13.val*u.a35.val +
    b.a14.val*u.a45.val))
    (pushDigit (head (q := q) (u.a25.val + b.a23.val*u.a35.val + b.a24.val*u.a45.val))
    (pushDigit (head (q := q) (u.a35.val + b.a34.val*u.a45.val))
    (pushDigit u.a45 0)))

@[inline] def price (c : Chart) (a : ByteArray) (u g : E q) :=
  dist a (index c (coreOf u g) (rowOf u g))

def clears (ps : Plans q) (v : Nat) : Bool :=
  let p := get ps v
  col p.build == v && col (mul p.clear p.build) == 0 && col (mul p.other p.build) == 0

@[inline] def fast (ps : Plans q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) :=
  let p := atN ps (col g)
  decide (price c a p.clear g + p.first.length ≤ budget) ||
    decide (price c a p.other g + p.last.length ≤ budget)

def quick (ps : Plans q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) : Bool :=
  fast ps c a budget (mirror g) ||
    (let z := inv g
     fast ps c a budget z || fast ps c a budget (mirror z)) ||
    fast ps c a budget g

def close (ps : Plans q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) : Bool :=
  quick ps c a budget g ||
    (decide (0 < budget) &&
      (steps.any (fun i => quick ps c a (budget-1) (move g i)) ||
       steps.any (fun i => quick ps c a (budget-1) (move (mirror g) i))))

def finish (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target : Nat) (g : E q) :=
  close ps c a (target-1) g || solves ps c a g (target-1) 2 ||
    exceptional keys g || solves ps c a g (target-1) 3 || solves ps c a g (target-1) 5

/-- Assemble the product from the lifted column, its transformed row,
and the lower block of the inverse residual. -/
@[inline] def assemble (p u : E q) (v : Nat) : E q :=
  let r := join q 0 v
  {p with
    a01 := r.a01
    a02 := r.a02
    a03 := r.a03
    a04 := r.a04
    a12 := p.a12 + u.a12
    a13 := p.a13 + u.a13 + p.a12*u.a23
    a23 := p.a23 + u.a23
    a14 := p.a14 + u.a14 + p.a12*u.a24 + p.a13*u.a34
    a24 := p.a24 + u.a24 + p.a23*u.a34
    a34 := p.a34 + u.a34}

@[inline] def sumRow (q : Nat) (t : Adds) (x y : Nat) : Nat :=
  let m := (q+1)*(q+1)
  t[x%m]![y%m]! + m*t[x/m]![y/m]!

@[inline] def rowOK (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Selectors q) (b : FixedBlock q) (r : Nat) : Bool :=
  cheap c a x.a b.first (target-t) r ||
    (let v := sumRow q add b.direction (atN rows r)
     !atN x.forward v || cheap c a x.b b.second (target-t) r ||
       finish ps c a keys target (assemble x.p.build back v))

def walk (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Selectors q) (b : FixedBlock q) (start : Nat) : Nat → Mask → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 ||
    (let i := select z
     rowOK ps c a keys target t add rows back x b (start+i) &&
       walk ps c a keys target t add rows back x b start n (z &&& ~~~((1 : Mask) <<< i.toUInt64)))

def sift (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (js : List Chunk)
    (middle back : E q) (down : Vector Mask (blocks q)) (x : Selectors q) : Bool :=
  let g := atN x.gates (lastOf middle x.backwards)
  g.allowed == 0 || (x.sym &&& atN down (coreOf middle x.backwards)) != 0 ||
    (let b : FixedBlock q := ⟨rowOf x.p.build back, g.rows,
       address c (coreOf middle x.a.delta), address c (coreOf middle x.b.delta)⟩
     js.all fun j =>
       let z := j.bits &&& atN b.rows (j.start/64)
       z == 0 || walk ps c a keys target t add rows back x b j.start 64 z)

def inspect (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t : Nat) (add : Adds) (xs : List (Selectors q))
    (activeBlock : Vector Bool c.reps.size) (down : Vector Mask (blocks q)) (h : Nat) : Bool :=
  !(atN activeBlock (address c h).id) ||
    (let js := active q c a target t h
     js.isEmpty ||
       (let rows := Vector.ofFn (n := width q) fun r => inverseRow q h r.val
        let b := join q h 0
        xs.all (sift ps c a keys target t add rows js b (inv b) down)))

def build (ps : Plans q) (rad : ByteArray) (v : Nat) :=
  let x := prepare ps rad v
  (ready x,compile x)

def portion (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (down : Vector Mask (blocks q)) (target radius split t : Nat) : Bool :=
  let rad := radii q radius
  let xs := (candidates ps t).map (build ps rad)
  xs.all Prod.fst &&
    (let f := inspect ps c a keys target t (adds q) (xs.map Prod.snd) (possible c a (target-t)) down
     Slices.all (fun i => f (permute q i)) 0 (blocks q) split)

def check (q cap target radius split undo : Nat) (keys ts : List Nat) : Bool :=
  let c := chart q
  let a := generate q c cap
  let ps := plans q radius
  let down := Vector.ofFn (n := blocks q) fun h => movesDown q h.val
  every (good ps radius) (count q) && permutes q undo && every (clears ps) (count q) &&
    ts.all (portion ps c a keys down target radius split)

end UnitriangularModularDiameter.Exact.FoldedSix.Direct
