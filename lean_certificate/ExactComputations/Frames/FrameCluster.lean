module

public import FrameRise

/-! # Grouping signed lifts by the two outer vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

/- A signed lift is stored with its inverse and its reflection. The two
column products that determine the end comparisons can be shared by
all lifts having the corresponding last column. A candidate is tested
individually only if it passes both comparisons. -/

variable {k q : Nat} {E F A : Type}

/-- Entries of a bucket have the same column and every cost is at least
the floor. The two properties are checked in the soundness proof. -/
structure Bucket (F A : Type) where
  sample : F
  floor : Nat
  members : List A

def insert (col : F → Nat) (key : A → F) (cost : A → Nat)
    (ds : List (Bucket F A)) (x : A) : List (Bucket F A) :=
  match ds with
  | [] => [⟨key x,cost x,[x]⟩]
  | d :: tail =>
    if col d.sample == col (key x) then
      ⟨d.sample,min d.floor (cost x),x :: d.members⟩ :: tail
    else ⟨key x,cost x,[x]⟩ :: d :: tail

def buckets (col : F → Nat) (key : A → F) (cost : A → Nat) (xs : List A) :=
  xs.foldl (insert col key cost) []

structure Offer (F : Type) where
  cost : Nat
  build : F
  back : F
  face : F
  reverse : F
  order : Nat

abbrev Block (F : Type) := Bucket F (Bucket F (Offer F))

structure Index (k q : Nat) (F : Type) where
  signs : Vector Nat (width (k+1) q)
  rows : Vector (List (Block F)) (width (k+1) q)

variable (o : Ops k q E) (z : Ops (k+1) q F) (u : Arithmetic F) (r : Link E F)

def proposal (p : Lift (k+1) F) (v : F) : Offer F :=
  let a := z.inv v
  let b := z.mirror v
  ⟨p.score,v,a,b,z.mirror a,z.col a * count (k+1) q + z.col b⟩

def offer (p : Lift (k+1) F) (s : Nat) := proposal z p (z.flip s p.build)

/-- Repeated signs can give identical matrices. Remove duplicates before
computing the end comparisons. -/
def offers [BEq F] (ps : Plans (k+1) q F) (t : Nat) :=
  let l := (candidates z ps t).flatMap fun i =>
    let p := get ps i
    (((List.range (signs k)).map fun s => z.flip s p.build).eraseDups.map (proposal z p))
  l.mergeSort (fun a b => a.order ≤ b.order)

def stable (ps : Plans (k+1) q F) :=
  all (fun v =>
    let x := z.column v
    all (fun s => (get ps (z.col (z.flip s x))).score == (get ps v).score)
      (signs (k+1))) (count (k+1) q)

def signFor (j : Nat) :=
  let a := z.join 0 j
  let goal := o.normal j
  ((List.range (signs k)).find? (fun s => z.row (z.flip s a) == goal)).getD 0

def sectionAt (ps : Plans (k+1) q F) (xs : List (Offer F)) (j : Nat) : List (Block F) :=
  if o.normal j == j then
    let a := z.mirror (z.join 0 j)
    let ys := xs.filter fun x => decide (x.cost ≤ (get ps (u.col x.reverse a)).score)
    (buckets z.col Offer.back Offer.cost ys).map fun d =>
      ⟨d.sample,d.floor,buckets z.col Offer.face Offer.cost d.members⟩
  else []

def index [BEq F] (ps : Plans (k+1) q F) (t : Nat) : Index k q F :=
  let xs := offers z ps t
  ⟨Vector.ofFn fun j => signFor o z j.val,
    Vector.ofFn fun j => sectionAt o z u ps xs j.val⟩

def testBlock (ps : Plans (k+1) q F) (accept : F → Bool) (b a h : F) (d : Block F) :=
  let i := (get ps (u.col b d.sample)).score
  decide (i < d.floor) || d.members.all fun c =>
    let j := (get ps (u.col h c.sample)).score
    decide (j < c.floor) || c.members.all fun x =>
      decide (i < x.cost) || decide (j < x.cost) || accept (u.mul x.build a)

def testRow (ps : Plans (k+1) q F) (accept : F → Bool) (ds : Index k q F) (b : E) :=
  let s := atV ds.signs (z.row (r.embed b))
  decide (s < signs k) &&
    (let v := r.embed (o.flip s b)
     let j := z.row v
     o.normal j == j &&
       (let l := atV ds.rows j
        l.isEmpty ||
          (let a := z.inv v
           l.all (testBlock u ps accept v a (z.mirror a)))))

def test (f : E → Bool) (b : E) :=
  f b && f (o.mirror b) &&
    (let a := o.inv b
     f a && f (o.mirror a))

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
