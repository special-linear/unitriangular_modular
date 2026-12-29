module

public import FramePaths

/-! # Sifting lifts with two simultaneous endpoint comparisons

For the inverse product the row depends just on the row of the residual,
and the column below the corner depends just on its block. Group rows by
the allowed values of their common corner. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q : Nat} {E : Type} (o : Ops k q E)

def possible (a : ByteArray) (bound off : Nat) : Nat → Bool
  | 0 => false
  | i+1 => decide (bound ≤ dist a (off+i)) || possible a bound off i

def present (c : Chart) (a : ByteArray) (bound : Nat) :=
  Vector.ofFn (n := c.reps.size) fun i => possible a bound (i.val*c.rows.size) c.rows.size

def candidates (ps : Plans k q E) (t : Nat) :=
  (List.range (count k q)).filter fun v =>
    o.normal v == v && (get ps v).word.length == t

abbrev Ends (q : Nat) := Vector Bool (q+1)

def allowed (ps : Plans k q E) (p : Lift k E) (u : Nat) : Ends q :=
  Vector.ofFn fun z => decide (p.score ≤ (get ps (z.val+(q+1)*u)).score)

def inverseRow (ps : Plans k q E) (p : Lift k E) (r : Nat) : Bool :=
  let v := o.mul (o.join 0 r) (o.inv p.build)
  decide (p.score ≤ (get ps (o.col (o.mirror v))).score)

def corner (p : Lift k E) (r : Nat) : Nat :=
  o.col (o.mul (o.join 0 r) (o.inv p.build)) % (q+1)

def tail (p : Lift k E) (h : Nat) : Nat :=
  o.col (o.mul (o.join h 0) (o.inv p.build)) / (q+1)

def groups (ps : Plans k q E) (p : Lift k E) : Vector (List Nat) (width k q) :=
  let rows := (List.range (width k q)).filter (inverseRow o ps p)
  let take := fun (e : Ends q) => rows.filter (fun r => atV e (corner o p r))
  let v := Vector.ofFn (n := width k q) fun u => allowed ps p u.val
  let cache := v.toList.eraseDups.map (fun e => (e,take e))
  Vector.ofFn fun u =>
    let e := atV v u.val
    match cache.find? (fun z => z.1 == e) with
    | some z => z.2
    | none => take e

structure Choice (k q : Nat) (E : Type) where
  p : Lift k E
  rows : Vector (List Nat) (width k q)

def prepare (ps : Plans k q E) (v : Nat) : Choice k q E :=
  let p := get ps v
  ⟨p,groups o ps p⟩

variable [BEq E]

def testRow (ps : Plans k q E) (xs : Options k q E) (c : Chart) (a : ByteArray)
    (keys : List Nat) (target t h : Nat) (p : Lift k E) (r : Nat) : Bool :=
  decide (dist a (index c h r) < target-t) ||
    (let g := o.mul p.build (o.inv (o.join h r))
     let budget := target - 1
     decide ((get ps (o.col (o.mirror g))).score < p.score) ||
       solves o ps xs c a g budget 1 || exceptional o keys g ||
       solves o ps xs c a g budget 2 || solves o ps xs c a g budget 4)

def inspect (ps : Plans k q E) (xs : Options k q E) (c : Chart) (a : ByteArray)
    (keys : List Nat) (target t : Nat) (ok : Vector Bool c.reps.size)
    (ys : List (Choice k q E)) (h : Nat) : Bool :=
  !(atV ok (address c h).id) ||
    ys.all fun x =>
      (atV x.rows (tail o x.p h)).all (testRow o ps xs c a keys target t h x.p)

/-- Use the same distribution of blocks for every column cost. -/
def permute (k q i : Nat) := (101119*i) % blocks k q

def permutes (k q u : Nat) :=
  all (fun h => permute k q (u*h % blocks k q) == h) (blocks k q)

def band (ps : Plans k q E) (xs : Options k q E) (c : Chart) (a : ByteArray)
    (keys : List Nat) (target split t : Nat) : Bool :=
  let ys := (candidates o ps t).map (prepare o ps)
  let ok := present c a (target-t)
  let f := inspect o ps xs c a keys target t ok ys
  Slices.all (fun i => f (permute k q i)) 0 (blocks k q) split

def check (cap target radius split u : Nat) (keys ts : List Nat) : Bool :=
  let c := chart o
  let a := generate o c cap
  let ps := plans o radius
  let xs := options o radius
  all (good o ps radius) (count k q) && permutes k q u &&
    ts.all (band o ps xs c a keys target split)

end UnitriangularModularDiameter.Exact.Frames
