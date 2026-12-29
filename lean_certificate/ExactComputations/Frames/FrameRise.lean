module

public import FrameProducts

/-! # Joining two successive column reductions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

namespace Relay

variable {k q : Nat} {E F : Type}

/-- Append an identity column, or keep the leading square. -/
structure Link (E F : Type) where
  embed : E → F
  front : F → E

abbrev Solver (E : Type) := Nat → E → Bool

variable (z : Ops (k+1) q F) (u : Arithmetic F) (r : Link E F)

def strip (paths : Paths (k+1) q F) (f : Solver E) (cap budget : Nat) (g : F) :=
  (atV paths (z.col g)).any fun v =>
    decide (v.cost + cap ≤ budget) ||
    (decide (v.cost ≤ budget) && f (budget-v.cost) (r.front (u.mul v.clear g)))

def checkEnds (w : Paths (k+1) q F) (f : Solver E) (cap budget : Nat) (g : F) :=
  strip z u r w f cap budget (z.mirror g) ||
  (let a := z.inv g
   strip z u r w f cap budget a || strip z u r w f cap budget (z.mirror a)) ||
    strip z u r w f cap budget g

def hunt (w : Paths (k+1) q F) (f : Solver E) (cap budget : Nat)
    (g : F) : Nat → Bool
  | 0 => checkEnds z u r w f cap budget g
  | d+1 =>
    checkEnds z u r w f cap budget g ||
    (decide (0 < budget) &&
     ((steps (k+1)).any (fun i => hunt w f cap (budget-1) (z.move g i) d) ||
      (steps (k+1)).any (fun i => hunt w f cap (budget-1) (z.move (z.mirror g) i) d)))

def finish [BEq F] (w : Paths (k+1) q F) (fast thorough : Solver E)
    (cap target : Nat) (keys : List Nat) (g : F) :=
  let d := target-1
  checkEnds z u r w fast cap d g ||
    hunt z u r w fast cap d g 1 || exceptional z keys g ||
    hunt z u r w thorough cap d g 1 || hunt z u r w thorough cap d g 2 ||
      hunt z u r w thorough cap d g 3

structure End (k : Nat) (F : Type) where
  p : Lift (k+1) F
  back : F

abbrev Directory (k q : Nat) (F : Type) := Vector (List (End k F)) (width (k+1) q)

def entry (ps : Plans (k+1) q F) (v : Nat) : End k F :=
  let p := get ps v
  ⟨p,z.inv p.build⟩

def rowGood (ps : Plans (k+1) q F) (j : Nat) (x : End k F) :=
  decide (x.p.score ≤ (get ps (z.col (z.mirror (z.mul (z.join 0 j) x.back)))).score)

def directory (ps : Plans (k+1) q F) (t : Nat) : Directory k q F :=
  let vs := (candidates z ps t).map (entry z ps)
  Vector.ofFn fun j => vs.filter (rowGood z ps j.val)

def checkOne (ps : Plans (k+1) q F) (accept : F → Bool) (b a : F) (x : End k F) :=
  decide ((get ps (u.col b x.back)).score < x.p.score) ||
    (let g := u.mul x.p.build a
     decide ((get ps (z.col (z.mirror g))).score < x.p.score) || accept g)

def residual (ps : Plans (k+1) q F) (ds : Directory k q F) (accept : F → Bool) (b : E) :=
  let v := r.embed b
  let l := atV ds (z.row v)
  l.isEmpty || l.all (checkOne z u ps accept v (z.inv v))

/-- Each pair gives a required residual length and the check at that
level. A short word can discharge all levels above its own length. -/
def cascade (o : Ops k q E) (f : Solver E) (tests : List (Nat × (E → Bool))) (b : E) :=
  tests.all fun x =>
    (decide (0 < x.1) && f (x.1-1) b) || restore o x.2 b

end Relay

namespace SizeEight

def adjacent (q : Nat) : Relay.Link (SizeSeven.E q) (E q) where
  embed := fun b => ⟨b.a01,b.a02,b.a12,b.a03,b.a13,b.a23,b.a04,b.a14,b.a24,b.a34,b.a05,b.a15,b.a25,b.a35,b.a45,b.a06,b.a16,b.a26,b.a36,b.a46,b.a56,0,0,0,0,0,0,0⟩
  front := fun b => ⟨b.a01,b.a02,b.a12,b.a03,b.a13,b.a23,b.a04,b.a14,b.a24,b.a34,b.a05,b.a15,b.a25,b.a35,b.a45,b.a06,b.a16,b.a26,b.a36,b.a46,b.a56⟩

end SizeEight

namespace SizeNine

def adjacent (q : Nat) : Relay.Link (SizeEight.E q) (E q) where
  embed := fun b => ⟨b.a01,b.a02,b.a12,b.a03,b.a13,b.a23,b.a04,b.a14,b.a24,b.a34,b.a05,b.a15,b.a25,b.a35,b.a45,b.a06,b.a16,b.a26,b.a36,b.a46,b.a56,b.a07,b.a17,b.a27,b.a37,b.a47,b.a57,b.a67,0,0,0,0,0,0,0,0⟩
  front := fun b => ⟨b.a01,b.a02,b.a12,b.a03,b.a13,b.a23,b.a04,b.a14,b.a24,b.a34,b.a05,b.a15,b.a25,b.a35,b.a45,b.a06,b.a16,b.a26,b.a36,b.a46,b.a56,b.a07,b.a17,b.a27,b.a37,b.a47,b.a57,b.a67⟩

end SizeNine

end UnitriangularModularDiameter.Exact.Frames
