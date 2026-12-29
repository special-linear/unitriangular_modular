module

public import FrameDrive

/-! # Comparisons on the inverse block before filling a row -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

set_option autoImplicit false

variable {k q : Nat} {E F : Type} (o : Ops k q E) (u : Arithmetic E)

/-- A diagonal sign fixing the chosen column can be used to decrease
the inner block of the inverse. The two sets of signs depend on separate
parts of the matrix. -/
def masksOf (k : Nat) (p : Nat → Bool) :=
  asMask ((List.range (2^k)).filter p)

def lower (h : Nat) :=
  let b := o.join h 0
  masksOf k fun s => decide (o.block (o.flip (2*s) b) < h)

def fixers (v : Nat) :=
  let b := o.column v
  masksOf k fun s => o.col (o.flip (2*s) b) == v

/-- After switching to a second lift, right multiplication of the
residual acts on its row independently of the inner block. -/
structure Change (k q : Nat) (E : Type) where
  delta : E
  cost : Nat
  shift : Vector Nat (width k q)

def change (p : Lift k E) (x : Cut k E) : Change k q E :=
  let h := u.mul (o.inv p.build) (o.inv x.clear)
  ⟨h,x.cost,Vector.ofFn fun i => u.row (o.join 0 i.val) h⟩

def changes [BEq E] (p : Lift k E) (xs : List (Cut k E)) :=
  ((xs.map (change o u p)).filter fun v => o.col v.delta == 0 && v.delta != o.zero)

structure Pass (k q : Nat) (E : Type) where
  basic : Selector k q E
  sym : Nat
  moves : List (Change k q E)

/-- Clear a column as far as a chosen initial segment. A different next
letter followed by a shortest known completion supplies another word. -/
def branches (ps : Plans k q E) (initial : Path k) (v : Nat) : Path k → List (Cut k E)
  | [] => []
  | t :: ts =>
    ((steps k).filterMap fun s =>
      let w := (get ps (next o v s)).word
      if s != t && w.length ≤ ts.length + 1 then
        some (cut o (initial ++ s :: w))
      else none) ++ branches ps (initial ++ [t]) (next o v t) ts

def alternatives [BEq E] (ps : Plans k q E) (v : Nat) :=
  let w := (get ps v).word
  let xs := compress (branches o ps [] v w)
  xs.filter (fun x => decide (x.cost ≤ w.length)) ++
    xs.filter (fun x => decide (w.length < x.cost))

def prepare [BEq E] (ps : Plans k q E) (ws : Paths k q E) (limit v : Nat) :=
  let b := select o ps v
  let l := atV ws v ++ (if 9 < limit then alternatives o ps v else [])
  Pass.mk b (fixers o v) ((changes o u b.p l).take limit)

structure Lookup (k q : Nat) where
  slot : Address
  cost : Nat
  shift : Vector Nat (width k q)

def lookup (c : Chart) (b : E) (x : Change k q E) : Lookup k q :=
  ⟨address c (u.block b x.delta),x.cost,x.shift⟩

def less (c : Chart) (a : ByteArray) (bound r : Nat) (t : Lookup k q) :=
  decide (t.cost + dist a (atRow c t.slot (atV t.shift r)) < bound)

variable (c : Chart) (a : ByteArray) (bound : Nat) (visit : Visit k E)

def test (down : Vector Nat (blocks k q)) (h : Nat) (z : Nat) (b back : E) (x : Pass k q E) :=
  let js := z &&& atV x.basic.rows (u.col b x.basic.back / (q+1))
  js == 0 || (x.sym &&& atV down (u.block b x.basic.back)) != 0 ||
    (let moves := x.moves.map (lookup u c b)
     scan (fun r => moves.any (less c a bound r) || visit back x.basic.p h r)
      0 (words (width k q)) js)

def inspect (ok : Vector Bool c.reps.size) (down : Vector Nat (blocks k q))
    (l : List (Pass k q E)) (t h : Nat) :=
  !(atV ok (address c h).id) ||
    (let z := active c a (bound-t) h (width k q)
     z == 0 ||
       (let b := o.join h 0
        l.all (test u c a bound visit down h z b (o.inv b))))

def sweep [BEq E] (ps : Plans k q E) (ws : Paths k q E) (down : Vector Nat (blocks k q))
    (limit depth t : Nat) :=
  let l := (candidates o ps t).map (prepare o u ps ws limit)
  let f := inspect o u c a bound visit (present c a (bound-t)) down l t
  Slices.all (fun i => f (permute k q i)) 0 (blocks k q) depth

def range [BEq E] [BEq F] (z : Ops (k+1) q F) (v : Arithmetic F) (r : Link E F)
    (d : Cluster.Data k q E F) (cap target threshold limit depth : Nat)
    (keys times inner : List Nat) :=
  let f := Cluster.pass o u d (Cluster.tests o z u v r d cap target keys times)
  let vis := Relay.visit o d.small u f
  let down := Vector.ofFn (n := blocks k q) fun h => lower o h.val
  inner.all (sweep o u d.chart d.labels threshold vis d.small d.inner down limit depth)

end UnitriangularModularDiameter.Exact.Frames.Relay.Alternates
