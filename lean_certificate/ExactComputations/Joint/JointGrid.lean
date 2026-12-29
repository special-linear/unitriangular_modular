module

public import JointProduct

/-! # Precomputed two-boundary tests for a row of signed column lifts -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

open Cluster

variable {k q : Nat} {E F : Type} (o : Ops k q E) (z : Ops (k+1) q F)
    (w : Center.Interior E F) (v : Arithmetic E) (u : Arithmetic F) (r : Link E F)

/-- Store the result of a path only when the two outer vectors were
cleared and the remaining coefficients form a middle square. -/
def cutAt [BEq F] (g : F) (f : Path (k+1)) : Option (Cut k E) :=
  let b := z.mul (run z f) g
  let c := w.core b
  if o.col c == 0 && b == w.frame 0 c then some ⟨f.length,c⟩ else none

def cuts [BEq E] [BEq F] (h : Search) (g : F) (n : Nat) :=
  let p := point z g
  compress ((List.range n).filterMap fun i => cutAt o z w g (trail k (q+1) h p i))

structure Proposal (k : Nat) (E F : Type) where
  x : Offer F
  prices : List (Cut k E)

abbrev Group (k : Nat) (E F : Type) := Bucket F (Bucket F (Proposal k E F))

def base (x : Offer F) (j : Nat) := z.mul x.build (z.inv (z.join 0 j))

def tag [BEq E] [BEq F] (h : Search) (n j : Nat) (x : Offer F) : Proposal k E F :=
  ⟨x,cuts o z w h (base z x j) n⟩

def expand [BEq E] [BEq F] (h : Search) (n j : Nat) (b : Block F) : Group k E F :=
  ⟨b.sample,b.floor,b.members.map fun a =>
    ⟨a.sample,a.floor,a.members.map (tag o z w h n j)⟩⟩

structure Groups (k q : Nat) (E F : Type) where
  signs : Vector Nat (width (k+1) q)
  rows : Vector (List (Group k E F)) (width (k+1) q)

def groups [BEq E] [BEq F] (ps : Plans (k+1) q F) (t : Nat)
    (h : Search) (n : Nat) : Groups k q E F :=
  let xs := offers z ps t
  ⟨Vector.ofFn fun j => signFor o z j.val,
    Vector.ofFn fun j => (sectionAt o z u ps xs j.val).map (expand o z w h n j.val)⟩

variable (ps : Plans (k+1) q F) (c : Chart) (a : ByteArray)
    (target : Nat) (accept : F → Bool)

def group (b g m : F) (mid : E) (d : Group k E F) :=
  let i := (get ps (u.col b d.sample)).score
  decide (i < d.floor) || d.members.all fun sub =>
    let j := (get ps (u.col m sub.sample)).score
    decide (j < sub.floor) || sub.members.all fun p =>
      decide (i < p.x.cost) || decide (j < p.x.cost) ||
      drops v c a target p.prices mid || accept (u.mul p.x.build g)

def checkRow (ds : Groups k q E F) (b : E) :=
  let s := atV ds.signs (z.row (r.embed b))
  decide (s < signs k) &&
    (let x := r.embed (o.flip s b)
     let j := z.row x
     o.normal j == j &&
       (let l := atV ds.rows j
        l.isEmpty ||
          (let g := z.inv x
           l.all (group v u ps c a target accept x g (z.mirror g) (w.core g)))))

def extended [BEq E] [BEq F] (d : Cluster.Data k q E F) (cap : Nat)
    (keys : List Nat) (t : Nat) (h : Search) (n : Nat) :=
  let pred := conclude o z v u r d cap target keys
  let rows := groups o z w u d.outer t h n
  (target-t,Cluster.test o (checkRow o z w v u r d.outer d.chart d.labels target pred rows))

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
