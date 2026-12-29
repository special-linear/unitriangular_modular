module

public import JointDescent

/-! # Clearing the two opposite boundaries of a middle square -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {k q : Nat} {E F : Type}

/-- The first row of the inverse is read starting at its right end. -/
def point (z : Ops (k+1) q F) (y : F) : Point :=
  ⟨z.col y/(q+1),z.col (z.mirror (z.inv y))/(q+1),z.col y%(q+1)⟩

/-- A representative of a pair of boundary vectors, the negative of a
column, and reflection in the smaller middle square. -/
structure Coordinates (E F : Type) where
  build : Point → F
  negate : Nat → E
  reflect : E → E

variable (o : Ops k q E) (z : Ops (k+1) q F) (w : Center.Interior E F)
    (u : Arithmetic E) (r : Coordinates E F)

def corner (p : Point) := z.col (z.inv (r.build p))%(q+1)

/-- Only a product with the stated action on the representative supplies
a usable estimate. -/
def clear [BEq F] (p : Point) (f : Path (k+1)) : Option (Cut k E) :=
  let b := z.mul (run z f) (r.build p)
  let c := w.core b
  if o.col c == 0 && b == w.frame 0 c then some ⟨f.length,c⟩ else none

def reductions [BEq E] [BEq F] (h : Search) (p : Point) (n : Nat) :=
  compress ((List.range n).filterMap fun i => clear o z w r p (trail k (q+1) h p i))

def drops (c : Chart) (a : ByteArray) (target : Nat) (ls : List (Cut k E)) (b : E) :=
  ls.any (fun l => decide (l.cost + value u c a l.clear b < target))

/-- The two column tests visible in the point. -/
def high (ps : Plans (k+1) q F) (t j : Nat) :=
  decide (t ≤ (get ps j).word.length)

def possible (ps : Plans (k+1) q F) (t x : Nat) :=
  (List.range (q+1)).any fun a => high ps t (a+(q+1)*x)

def vectors (ps : Plans (k+1) q F) (t : Nat) :=
  (List.range (count k q)).filter (possible ps t)

/-- The list of vectors is short. Use dense indices for its square. -/
structure Directory (E : Type) where
  keys : Array Nat
  lookup : Array Nat
  data : Array (Array (Array E))

def directory (l : List Nat) (m width : Nat) (f : Point → E) : Directory E :=
  let tab := l.toArray
  ⟨tab, Array.ofFn (n := width) fun i => l.idxOf i.val,
    tab.map fun v => tab.map fun s => Array.ofFn (n := m) fun a => f ⟨v,s,a.val⟩⟩

structure Actions (k : Nat) (E : Type) where
  viable : Bool
  turn : Nat
  cost : Nat
  cuts : List (Cut k E)
  deriving Inhabited

def entry [BEq E] [BEq F] (ps : Plans (k+1) q F) (t : Nat) (h : Search)
    (n : Nat) (p : Point) : Actions k E :=
  if high ps t (p.a + (q+1)*p.v) then
    let a := corner z r p
    if high ps t (a + (q+1)*p.s) then
      let cs := reductions o z w r h p n
      ⟨true,a,(cs.head?.map Cut.cost).getD 100,cs⟩
    else default
  else default

def catalog [BEq E] [BEq F] (ps : Plans (k+1) q F) (t : Nat) (h : Search) (n : Nat) :=
  directory (vectors ps t) (q+1) (count k q) (entry o z w r ps t h n)

structure Probe (E : Type) where
  key : Nat
  neg : E

structure Pair where
  source : Nat
  opposite : Nat
  deriving Inhabited

/-- The third and fourth column comparisons can be made before pairing
the surviving vectors. -/
def probes (l : List Nat) := l.map fun i => Probe.mk i (r.negate i)

def images (d : Directory (Actions k E)) (b : E) (l : List (Probe E)) : List Pair :=
  l.foldl (fun pairs x =>
    let j := d.lookup[u.col b x.neg]!
    if j < d.keys.size then ⟨d.lookup[x.key]!,j⟩ :: pairs else pairs) []

def prefer (v : Nat) := decide (v ≤ o.col (r.negate v))

variable (c : Chart) (a : ByteArray) (target : Nat) (accept : F → Bool)
    (d : Directory (Actions k E))

def compareAt (b h : E) (x y : Pair) (i : Nat) :=
  let l := d.data[x.source]![y.source]![i]!
  !l.viable ||
    (let g := d.data[x.opposite]![y.opposite]![l.turn]!
     !g.viable ||
       (if l.cost ≤ g.cost then drops u c a target l.cuts b || drops u c a target g.cuts h
        else drops u c a target g.cuts h || drops u c a target l.cuts b) ||
       accept (z.mul (r.build ⟨d.keys[x.source]!,d.keys[y.source]!,i⟩) (w.frame 0 b)))

def pairs (lv ls : List (Probe E)) (b h : E) :=
  let xs := images u d h lv
  let ys := images u d (r.reflect b) ls
  xs.all fun x => ys.all fun y => all (compareAt z w u r c a target accept d b h x y) ((q+1)/2+1)

/-- The value used for comparing orientations need not be injective. -/
def order (b : E) := (address c (o.block b)).id

def examine (lv ls : List (Probe E)) (i : Nat) (b : E) :=
  decide (order o c (r.reflect b) < i) ||
    (let h := o.inv b
     decide (order o c h < i) || decide (order o c (r.reflect h) < i) ||
       pairs z w u r c a target accept d lv ls b h)

def slice (lv ls : List (Probe E)) (i : Nat) :=
  let root := c.reps[i]!
  all (fun j => examine o z w u r c a target accept d lv ls i (o.join root c.rows[j]!)) c.rows.size

def check [BEq E] [BEq F] (ps : Plans (k+1) q F) (h : Search) (t n depth : Nat) :=
  let l := vectors ps t
  let d := catalog o z w r ps t h n
  let lv := probes r (l.filter (prefer o r))
  let ls := probes r l
  Slices.all (slice o z w u r c a target accept d lv ls) 0 c.reps.size depth

def coordsEight (q : Nat) : Coordinates (SizeSeven.E q) (SizeEight.E q) where
  build := fun p => ⟨-SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (p.s)))))),
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (p.s))))),0,
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (p.s)))),0,0,
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (p.s))),0,0,0,
    -SizeEight.head (SizeEight.dropDigit q (p.s)),0,0,0,0,
    -SizeEight.head (p.s),0,0,0,0,0,
    SizeEight.head p.a,
    SizeEight.head (p.v),
    SizeEight.head (SizeEight.dropDigit q (p.v)),
    SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (p.v))),
    SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (p.v)))),
    SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (p.v))))),
    SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (p.v))))))⟩
  negate := fun x => ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    -SizeSeven.head (x),
    -SizeSeven.head (SizeSeven.dropDigit q (x)),
    -SizeSeven.head (SizeSeven.dropDigit q (SizeSeven.dropDigit q (x))),
    -SizeSeven.head (SizeSeven.dropDigit q (SizeSeven.dropDigit q (SizeSeven.dropDigit q (x)))),
    -SizeSeven.head (SizeSeven.dropDigit q (SizeSeven.dropDigit q (SizeSeven.dropDigit q (SizeSeven.dropDigit q (x))))),
    -SizeSeven.head (SizeSeven.dropDigit q (SizeSeven.dropDigit q (SizeSeven.dropDigit q (SizeSeven.dropDigit q (SizeSeven.dropDigit q (x))))))⟩
  reflect := fun b => ⟨b.a45,b.a35,b.a34,b.a25,b.a24,b.a23,b.a15,b.a14,b.a13,b.a12,b.a05,b.a04,b.a03,b.a02,b.a01,0,0,0,0,0,0⟩

def coordsNine (q : Nat) : Coordinates (SizeEight.E q) (SizeNine.E q) where
  build := fun p => ⟨-SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.s))))))),
    -SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.s)))))),0,
    -SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.s))))),0,0,
    -SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.s)))),0,0,0,
    -SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (p.s))),0,0,0,0,
    -SizeNine.head (SizeNine.dropDigit q (p.s)),0,0,0,0,0,
    -SizeNine.head (p.s),0,0,0,0,0,0,
    SizeNine.head p.a,
    SizeNine.head (p.v),
    SizeNine.head (SizeNine.dropDigit q (p.v)),
    SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (p.v))),
    SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.v)))),
    SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.v))))),
    SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.v)))))),
    SizeNine.head (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (SizeNine.dropDigit q (p.v)))))))⟩
  negate := fun x => ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    -SizeEight.head (x),
    -SizeEight.head (SizeEight.dropDigit q (x)),
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (x))),
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (x)))),
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (x))))),
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (x)))))),
    -SizeEight.head (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (SizeEight.dropDigit q (x)))))))⟩
  reflect := fun b => ⟨b.a56,b.a46,b.a45,b.a36,b.a35,b.a34,b.a26,b.a25,b.a24,b.a23,b.a16,b.a15,b.a14,b.a13,b.a12,b.a06,b.a05,b.a04,b.a03,b.a02,b.a01,0,0,0,0,0,0,0⟩

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
