module

public import FrameFilter
public import SixTails

/-! # Passing possible high-distance matrices to a second lift

For a fixed cost the inverse row and column tests depend only on a
row and a transformed column. Store the admissible row sets as bit
masks, intersect with the rows of sufficient length, and test the
remaining entries one at a time. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q : Nat} {E : Type} (o : Ops k q E)

def restore (f : E → Bool) (g : E) :=
  (List.range (signs k)).all fun s =>
    let b := o.flip s g
    f b && f (o.mirror b) &&
      let u := o.inv b
      f u && f (o.mirror u)

def asMask (l : List Nat) : Nat :=
  l.foldl (fun x i => x ||| (1 <<< i)) 0

def gate (ps : Plans k q E) (p : Lift k E) : Vector Nat (width k q) :=
  let rows := (List.range (width k q)).filter (inverseRow o ps p)
  let take := fun (e : Ends q) => asMask (rows.filter (fun r => atV e (corner o p r)))
  let v := Vector.ofFn (n := width k q) fun u => allowed ps p u.val
  let cache := v.toList.eraseDups.map (fun e => (e,take e))
  Vector.ofFn fun u =>
    let e := atV v u.val
    match cache.find? (fun z => z.1 == e) with
    | some z => z.2
    | none => take e

def words (n : Nat) := (n+63)/64

def masks (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => masks p i ||| ((FoldedSix.packMask p (64*i) 64 0).toNat <<< (64*i))

def scan (p : Nat → Bool) (start : Nat) : Nat → Nat → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 || (FoldedSix.Chinese.scanBits p start 64 z.toUInt64 &&
      scan p (start+64) n (z >>> 64))

def active (c : Chart) (a : ByteArray) (bound h n : Nat) :=
  let b := address c h
  masks (fun r => decide (r < n) && decide (bound ≤ dist a (atRow c b r))) (words n)

structure Selector (k q : Nat) (E : Type) where
  p : Lift k E
  back : E
  rows : Vector Nat (width k q)

def select (ps : Plans k q E) (v : Nat) : Selector k q E :=
  let p := get ps v
  ⟨p,o.inv p.build,gate o ps p⟩

abbrev Last (E : Type) := E → E → Nat
abbrev Visit (k : Nat) (E : Type) := E → Lift k E → Nat → Nat → Bool

def inspect (c : Chart) (a : ByteArray) (ok : Vector Bool c.reps.size)
    (last : Last E) (visit : Visit k E) (l : List (Selector k q E)) (bound h : Nat) :=
  !(atV ok (address c h).id) ||
    (let z := active c a bound h (width k q)
     z == 0 ||
       (let b := o.join h 0
        let u := o.inv b
        l.all fun x =>
          let js := z &&& atV x.rows (last b x.back / (q+1))
          js == 0 || scan (visit u x.p h) 0 (words (width k q)) js))

def sweep (ps : Plans k q E) (c : Chart) (a : ByteArray) (last : Last E)
    (visit : Visit k E) (depth target t : Nat) :=
  let l := (candidates o ps t).map (select o ps)
  let f := inspect o c a (present c a (target-t)) last visit l (target-t)
  Slices.all (fun i => f (permute k q i)) 0 (blocks k q) depth

end UnitriangularModularDiameter.Exact.Frames.Relay
