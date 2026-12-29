module

public import JointDescent
public import FrameAlternates

/-! # Precomputing reductions for the row and column of a lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Stages

set_option autoImplicit false

variable {k q : Nat} {E : Type} (o : Ops k q E) (u : Arithmetic E)

/-- A fixed normalized column and a row of the inverse residual
determine two boundary vectors. Clearing them in advance leaves one
product in the middle square. -/
structure Trial (k : Nat) (E : Type) where
  act : E
  cuts : List (Cut k E)

def planFor (m : Nat) (h : Joint.Search) (p : Joint.Point) (seed : Nat) :
    (n : Nat) → Path n
  | 0 => []
  | k+1 => Joint.trail k m h p seed

def offerWord (b : E) (w : Path k) :=
  let v := o.mul (run o w) b
  if o.col v == 0 then some (Cut.mk (k := k) w.length v) else none

def propose [BEq E] (h : Joint.Search) (n : Nat) (p : Lift k E) (r : Nat) :=
  let b := delta o p r
  let v := o.col b
  let x := Joint.Point.mk (v/(q+1)) (o.col (o.mirror (o.inv b))/(q+1)) (v%(q+1))
  let cs := compress ((List.range n).filterMap fun j =>
    offerWord o b (planFor (q+1) h x j k))
  Trial.mk b cs

abbrev Panel (k q : Nat) (E : Type) := Vector (Trial k E) (width k q)

def entry [BEq E] (ps : Plans k q E) (h : Joint.Search) (n : Nat) (p : Lift k E) (r : Nat) :=
  if inverseRow o ps p r then propose o h n p r
  else Trial.mk (delta o p r) []

def stage [BEq E] (ps : Plans k q E) (h : Joint.Search) (n t : Nat) :=
  Vector.ofFn (n := count k q) fun j =>
    let p := get ps j.val
    if o.normal j.val == j.val && p.word.length == t then
      some (Vector.ofFn (n := width k q) fun r => entry o ps h n p r.val)
    else none

def early (ps : Plans k q E) (c : Chart) (a : ByteArray) (bound : Nat)
    (f : E → Bool) (bank : Vector (Option (Panel k q E)) (count k q)) : Visit k E :=
  fun back p h r =>
    match atV bank (o.col p.build) with
    | none => Relay.visit o ps u f back p h r
    | some l =>
      letI : Inhabited (Trial k E) := ⟨⟨o.zero,[]⟩⟩
      let v := atV l r
      v.cuts.any (fun x => decide (x.cost + value u c a x.clear back < bound)) ||
       (let g := u.mul v.act back
        decide ((get ps (o.col (o.mirror g))).score < p.score) || f g)

def sweep [BEq E] (ps : Plans k q E) (c : Chart) (a : ByteArray) (bound : Nat)
    (f : E → Bool) (ws : Paths k q E) (down : Vector Nat (blocks k q))
    (limit depth : Nat) (h : Joint.Search) (n t : Nat) :=
  let bank := stage o ps h n t
  let vis := early o u ps c a bound f bank
  Alternates.sweep o u c a bound vis ps ws down limit depth t

end UnitriangularModularDiameter.Exact.Frames.Relay.Stages
