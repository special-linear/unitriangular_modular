module

public import LiftFrames

/-! # Column paths for the upper tests

Starting at the desired column, search for short paths to the identity
column. Each additional path supplies a possible short product. Only
its length and its actual effect matter. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q : Nat} {E : Type} (o : Ops k q E)

def next (v : Nat) (t : Step k) := o.col (o.move (o.column v) t)

def radii (radius : Nat) : ByteArray := Id.run do
  let mut a := (emptyBytes (count k q)).set! 0 1
  for d in [1:radius+1] do
    for v in [0:count k q] do
      if a[v]! == d.toUInt8 then
        for t in steps k do a := visit a (next o v t) (d+1).toUInt8
  return a

def path (a : ByteArray) (order : Path k) (v : Nat) : Nat → Path k
  | 0 => []
  | n+1 =>
    match order.find? (fun t => a[next o v t]! < a[v]!) with
    | none => []
    | some t => t :: path a order (next o v t) n

def trial (a : ByteArray) (v seed : Nat) : Nat → Path k
  | 0 => []
  | n+1 =>
    let opts := (steps k).filter fun t => a[next o v t]! < a[v]!
    if h : opts.length = 0 then []
    else
      let t := opts[seed % opts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))
      t :: trial a (next o v t) ((seed*16807+17)%2147483647) n

/-- Fill the gaps of a ternary column with arbitrary signs and then
clear the resulting run of nonzero entries. -/
def ternary (k v s : Nat) : Path k :=
  let digit (i : Nat) := (v / 3^i)%3
  let sign (i : Nat) := if i > k then false
    else if digit i == 0 then s.testBit i else digit i == 2
  let active := (List.finRange (k+1)).dropWhile fun i => digit i.val == 0
  let gaps := active.reverse.filter fun i => digit i.val == 0
  (gaps.map fun i => (i,sign i.val != sign (i.val+1))) ++
    active.map fun i => (i,sign i.val == sign (i.val+1))

structure Lift (k : Nat) (E : Type) where
  word : Path k
  build : E
  clear : E
  score : Nat

def plan (a : ByteArray) (radius v : Nat) : Lift k E :=
  let w := path o a (steps k) v radius
  ⟨w,run o (undo w),run o w,w.length * count k q + o.normal v⟩

abbrev Plans (k q : Nat) (E : Type) := Vector (Lift k E) (count k q)

def plans (radius : Nat) : Plans k q E :=
  let a := radii o radius
  Vector.ofFn fun i => plan o a radius i.val

@[inline] def get (ps : Plans k q E) (v : Nat) :=
  ps[v % count k q]'(Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _)))

def good (ps : Plans k q E) (radius v : Nat) : Bool :=
  let p := get ps v
  let u := o.normal v
  o.col p.build == v && decide (p.word.length ≤ radius) &&
    p.score == (get ps u).score && o.normal u == u &&
    (List.range (signs k)).any fun s => o.col (o.flip s (o.column v)) == u

structure Cut (k : Nat) (E : Type) where
  cost : Nat
  clear : E

def cut (w : Path k) : Cut k E := ⟨w.length,run o w⟩

def suggestions (a : ByteArray) (radius v : Nat) : List (Path k) :=
  let w := path o a (steps k).reverse v radius
  if q == 2 then
    let mask := (List.range (k+1)).foldl (fun u i =>
      if (v / 3^i)%3 == 0 then u + 2^i else u) 0
    w :: (((List.range (signs k)).filter (fun s => s &&& mask == s)).map (ternary k v))
  else w :: ((List.range 8).map (fun i => trial o a v (101119*(i+1)) radius))

abbrev Options (k q : Nat) (E : Type) := Vector (List (Cut k E)) (count k q)

def options (radius : Nat) : Options k q E :=
  let a := radii o radius
  Vector.ofFn fun i => (suggestions o a radius i.val).map (cut o)

def clears (c : Chart) (a : ByteArray) (g : E) (budget : Nat) (u : Cut k E) : Bool :=
  let r := o.mul u.clear g
  o.col r == 0 && decide (estimate o c a r + u.cost ≤ budget)

def short (ps : Plans k q E) (xs : Options k q E) (c : Chart) (a : ByteArray)
    (g : E) (budget : Nat) : Bool :=
  let v := o.col g
  let p := get ps v
  clears o c a g budget ⟨p.word.length,p.clear⟩ ||
    (atV xs v).any (clears o c a g budget)

def test (ps : Plans k q E) (xs : Options k q E) (c : Chart) (a : ByteArray)
    (g : E) (budget : Nat) : Bool :=
  short o ps xs c a (o.mirror g) budget ||
    (let h := o.inv g
     short o ps xs c a h budget || short o ps xs c a (o.mirror h) budget) ||
    short o ps xs c a g budget

def solves (ps : Plans k q E) (xs : Options k q E) (c : Chart) (a : ByteArray)
    (g : E) (budget : Nat) : Nat → Bool
  | 0 => test o ps xs c a g budget
  | depth+1 => test o ps xs c a g budget ||
    (decide (0 < budget) &&
      ((steps k).any (fun i => solves ps xs c a (o.move g i) (budget-1) depth) ||
        (steps k).any (fun i => solves ps xs c a (o.move (o.mirror g) i) (budget-1) depth)))

def exceptional [BEq E] (keys : List Nat) (g : E) : Bool :=
  keys.any fun t => (List.range (signs k)).any fun s =>
    let b := o.flip s (o.read t)
    g == b || g == o.mirror b || g == o.inv b || g == o.mirror (o.inv b)

end UnitriangularModularDiameter.Exact.Frames
