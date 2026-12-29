module

public import FrameDrive

/-! # The highest column cost and a single nonzero corner -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

namespace Relay.Center

variable {k q : Nat} {E F : Type}

/-- Retain a middle square and prescribe the top-right coefficient. -/
structure Interior (E F : Type) where
  frame : Nat → E → F
  core : F → E

variable (o : Ops k q E) (z : Ops (k+1) q F) (w : Interior E F)
    (v : Arithmetic E)

def lastColumns (ps : Plans (k+1) q F) (radius a : Nat) :=
  all (fun j =>
    (z.normal j != j || (get ps j).word.length != radius || j == a) &&
      (decide ((get ps j).score < (get ps a).score) || j == a || j == q+1-a)) (count (k+1) q)

/-- Signed bidiagonal multipliers in the middle square. -/
def factor (s : Nat) :=
  let b := run o ((List.finRange (k+1)).dropLast.map fun i => (i,true))
  o.flip s b

def multipliers := (List.range (2^k)).map (factor o)

/-- Form a corner with a bidiagonal middle square by conjugating a
first-row addition. Reversing the word gives the inverse multiplier. -/
def word (k a : Nat) (negative : Bool) : Path (k+1) :=
  let tail := (List.finRange (k+2)).drop 1
  let row := fun s => List.replicate a ((0 : Fin (k+2)),s)
  row (!negative) ++ (tail.dropLast.map fun i => (i,true)) ++
    (tail.reverse.map fun i => (i,false)) ++ row negative ++ (tail.map fun i => (i,true))

def certified [BEq F] (a cost : Nat) :=
  let u := word k a false
  let t := undo (word k a true)
  let x := run z u
  let y := run z t
  decide (u.length ≤ cost) && decide (t.length ≤ cost) &&
    all (fun s =>
      let b := factor o s
      decide (2*s < signs (k+1)) && o.col b == 0 &&
      z.flip (2*s) x == w.frame a b && z.flip (2*s) y == w.frame a (o.inv b)) (2^k)

def simple (c : Chart) (labels : ByteArray) (cost target : Nat)
    (ls : List E) (b : E) :=
  let hit := fun g h => decide (value v c labels g h + cost < target)
  ls.any (fun x => hit x b) || ls.any (fun x => hit b x) ||
    (let a := o.inv b
     ls.any (fun x => hit x a) || ls.any (fun x => hit a x))

def check (c : Chart) (labels : ByteArray) (cost target a depth : Nat) (accept : F → Bool) :=
  let ls := multipliers o
  Slices.all (fun i =>
    let h := c.reps[i]!
    all (fun j =>
      let b := o.join h c.rows[j]!
      simple o v c labels cost target ls b || accept (w.frame a b)) c.rows.size)
    0 c.reps.size depth

end Relay.Center

namespace SizeEight

def interior (q : Nat) : Relay.Center.Interior (SizeSeven.E q) (E q) where
  frame := fun a b => ⟨0,0,b.a01,0,b.a02,b.a12,0,b.a03,b.a13,b.a23,0,b.a04,b.a14,b.a24,b.a34,0,b.a05,b.a15,b.a25,b.a35,b.a45,head a,0,0,0,0,0,0⟩
  core := fun y => ⟨y.a12,y.a13,y.a23,y.a14,y.a24,y.a34,y.a15,y.a25,y.a35,y.a45,y.a16,y.a26,y.a36,y.a46,y.a56,0,0,0,0,0,0⟩

end SizeEight

namespace SizeNine

def interior (q : Nat) : Relay.Center.Interior (SizeEight.E q) (E q) where
  frame := fun a b => ⟨0,0,b.a01,0,b.a02,b.a12,0,b.a03,b.a13,b.a23,0,b.a04,b.a14,b.a24,b.a34,0,b.a05,b.a15,b.a25,b.a35,b.a45,0,b.a06,b.a16,b.a26,b.a36,b.a46,b.a56,head a,0,0,0,0,0,0,0⟩
  core := fun y => ⟨y.a12,y.a13,y.a23,y.a14,y.a24,y.a34,y.a15,y.a25,y.a35,y.a45,y.a16,y.a26,y.a36,y.a46,y.a56,y.a17,y.a27,y.a37,y.a47,y.a57,y.a67,0,0,0,0,0,0,0⟩

end SizeNine

end UnitriangularModularDiameter.Exact.Frames
