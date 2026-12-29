module

public import SixCuts
public import FrameSeven
public import FrameFilter

/-! # Lifting large lengths from six rows to seven

First group the possible last columns by the first row of the inverse
residual. The remaining endpoint comparisons use the actual residual.
A solver for six rows can then be called repeatedly, always with the
remaining budget after a specified column clearing. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

variable {q : Nat}

abbrev Table (q : Nat) := Plans 5 q (E q)
abbrev Extra (q : Nat) := Options 5 q (E q)
abbrev Solver (q : Nat) := Nat → FoldedSix.E q → Bool

@[inline] def embed (b : FoldedSix.E q) : E q :=
  ⟨b.a01,b.a02,b.a12,b.a03,b.a13,b.a23,b.a04,b.a14,b.a24,b.a34,
   b.a05,b.a15,b.a25,b.a35,b.a45,0,0,0,0,0,0⟩

@[inline] def leadingSix (g : E q) : FoldedSix.E q :=
  ⟨g.a01,g.a02,g.a12,g.a03,g.a13,g.a23,g.a04,g.a14,g.a24,g.a34,
   g.a05,g.a15,g.a25,g.a35,g.a45⟩

@[inline] def attempt (f : Solver q) (cap budget : Nat) (g : E q) (u : Cut 5 (E q)) :=
  let b := mul u.clear g
  col b == 0 &&
    (decide (u.cost + cap ≤ budget) ||
      (decide (u.cost ≤ budget) && f (budget-u.cost) (leadingSix b)))

def strip (ps : Table q) (xs : Option (Extra q)) (f : Solver q) (cap budget : Nat) (g : E q) :=
  let v := col g
  let p := get ps v
  attempt f cap budget g ⟨p.word.length,p.clear⟩ ||
    match xs with
    | none => false
    | some ys => (atV ys v).any (attempt f cap budget g)

def checkEnds (ps : Table q) (xs : Option (Extra q)) (f : Solver q) (cap budget : Nat) (g : E q) :=
  strip ps xs f cap budget (mirror g) ||
   (let z := inv g
    strip ps xs f cap budget z || strip ps xs f cap budget (mirror z)) ||
   strip ps xs f cap budget g

def hunt (ps : Table q) (xs : Option (Extra q)) (f : Solver q) (cap budget : Nat)
    (g : E q) : Nat → Bool
  | 0 => checkEnds ps xs f cap budget g
  | d+1 =>
    checkEnds ps xs f cap budget g ||
    (decide (0 < budget) &&
     ((steps 5).any (fun i => hunt ps xs f cap (budget-1) (move g i) d) ||
      (steps 5).any (fun i => hunt ps xs f cap (budget-1) (move (mirror g) i) d)))

def finish (ps : Table q) (xs : Extra q) (fast thorough : Solver q)
    (cap target : Nat) (keys : List Nat) (g : E q) :=
  let d := target-1
  checkEnds ps none fast cap d g || checkEnds ps (some xs) fast cap d g ||
    hunt ps none fast cap d g 1 || exceptional (ops q) keys g ||
    hunt ps (some xs) thorough cap d g 1 || hunt ps (some xs) thorough cap d g 2 ||
      hunt ps (some xs) thorough cap d g 3

structure End (q : Nat) where
  p : Lift 5 (E q)
  back : E q

abbrev Directory (q : Nat) := Vector (List (End q)) (width 5 q)

def entry (ps : Table q) (v : Nat) : End q :=
  let p := get ps v
  ⟨p,inv p.build⟩

def rowGood (ps : Table q) (r : Nat) (x : End q) :=
  decide (x.p.score ≤ (get ps (col (mirror (mul (join q 0 r) x.back)))).score)

def directory (ps : Table q) (t : Nat) : Directory q :=
  let vs := (candidates (ops q) ps t).map (entry ps)
  Vector.ofFn fun r => vs.filter (rowGood ps r.val)

@[inline] def endCol (b u : E q) :=
  pushDigit (head (q := q) (b.a06.val + u.a06.val + b.a01.val*u.a16.val + b.a02.val*u.a26.val +
    b.a03.val*u.a36.val + b.a04.val*u.a46.val + b.a05.val*u.a56.val))
    (pushDigit (head (q := q) (b.a16.val + u.a16.val + b.a12.val*u.a26.val + b.a13.val*u.a36.val +
      b.a14.val*u.a46.val + b.a15.val*u.a56.val))
    (pushDigit (head (q := q) (b.a26.val + u.a26.val + b.a23.val*u.a36.val + b.a24.val*u.a46.val +
      b.a25.val*u.a56.val))
    (pushDigit (head (q := q) (b.a36.val + u.a36.val + b.a34.val*u.a46.val + b.a35.val*u.a56.val))
    (pushDigit (head (q := q) (b.a46.val + u.a46.val + b.a45.val*u.a56.val))
    (pushDigit (head (q := q) (b.a56.val + u.a56.val)) 0)))))

def checkOne (ps : Table q) (accept : E q → Bool) (b : E q) (x : End q) :=
  decide ((get ps (endCol b x.back)).score < x.p.score) ||
    (let g := mul x.p.build (inv b)
     decide ((get ps (col (mirror g))).score < x.p.score) || accept g)

def residual (ps : Table q) (ds : Directory q) (accept : E q → Bool) (b : FoldedSix.E q) :=
  let v := embed b
  (atV ds (row v)).all (checkOne ps accept v)

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
