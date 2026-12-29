module

public import OddBands

/-! # Constructing signed column lists only when needed -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

namespace Deferred

open Cluster

variable {k q : Nat} {E F : Type}

/-- Retain a row once it has been used. Short reductions settle most
inputs without consulting the index for a larger budget. -/
def entries {α : Type} {n : Nat} (f : Fin n → α) : Vector (Thunk α) n :=
  Vector.ofFn fun i => Thunk.mk fun _ => f i

def fetch {α : Type} [Inhabited α] {n : Nat} (v : Vector (Thunk α) n) (i : Nat) : α :=
  if h : i < n then v[i].get else default

theorem fetch_eq {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Nat) :
    fetch (entries f) i = atV (Vector.ofFn f) i := by
  by_cases hi : i < n
  · simp [fetch,entries,atV,getElem!_pos,hi,Thunk.get]
  · have hn : ¬ i < (Vector.ofFn f).toArray.size := by simpa using hi
    simp only [fetch,hi,↓reduceDIte,atV,getElem!_neg (Vector.ofFn f).toArray i hn]

/-- The index holds a single table shared by every orientation. -/
structure Bank (k q : Nat) (F : Type) where
  signs : Vector Nat (width (k+1) q)
  rows : Vector (Thunk (List (Block F))) (width (k+1) q)

variable (o : Ops k q E) (z : Ops (k+1) q F) (w : Center.Interior E F)
    (v : Arithmetic E) (u : Arithmetic F) (r : Link E F) (d : Cluster.Data k q E F)

@[noinline] def bank [BEq F] (ps : Plans (k+1) q F) (t : Nat) : Bank k q F :=
  let xs := offers z ps t
  ⟨Vector.ofFn fun j => signFor o z j.val,
   entries fun j => sectionAt o z u ps xs j.val⟩

def check (ps : Plans (k+1) q F) (accept : F → Bool) (ds : Bank k q F) (b : E) :=
  let s := atV ds.signs (z.row (r.embed b))
  decide (s < signs k) &&
    (let x := r.embed (o.flip s b)
     let j := z.row x
     o.normal j == j &&
       (let l := fetch ds.rows j
        l.isEmpty ||
          (let a := z.inv x
           l.all (testBlock u ps accept x a (z.mirror a)))))

theorem check_eq [BEq F] (ps : Plans (k+1) q F) (t : Nat) (accept : F → Bool) :
    check o z u r ps accept (bank o z u ps t) =
      Cluster.testRow o z u r ps accept (Cluster.index o z u ps t) := by
  funext b
  simp only [check,bank,fetch_eq,Cluster.testRow,Cluster.index]
  rfl

def tests [BEq F] (cap target : Nat) (keys times : List Nat) :=
  let accept := conclude o z v u r d cap target keys
  times.map fun t =>
    let ds := bank o z u d.outer t
    (target-t, Cluster.test o (check o z u r d.outer accept ds))

theorem tests_eq [BEq F] (cap target : Nat) (keys times : List Nat) :
    tests o z v u r d cap target keys times = Cluster.tests o z v u r d cap target keys times := by
  simp only [tests,Cluster.tests,check_eq]

def range [BEq E] [BEq F] (cap target t limit layers depth : Nat)
    (keys times inner : List Nat) (h : Search) (n : Nat) :=
  let front := extended o z w v u r target d cap keys t h n
  let more := front :: tests o z v u r d cap target keys times
  let f := tryLifts o v d depth (target-t) more
  let pairs := Joint.prepare k (q+1) 24
  let down := Vector.ofFn (n := blocks k q) fun h => Alternates.lower o h.val
  inner.all (Stages.sweep o v d.small d.chart d.labels (target-t) f d.inner down
    limit layers pairs (min 4 n))

theorem range_eq [BEq E] [BEq F] (cap target t limit layers depth : Nat)
    (keys times inner : List Nat) (h : Search) (n : Nat) :
    range o z w v u r d cap target t limit layers depth keys times inner h n =
      Joint.range o z w v u r d cap target t limit layers depth keys times inner h n := by
  simp only [range,Joint.range,tests_eq]

def quinary (keys inner : List Nat) :=
  range SizeSeven.quinaryOps SizeEight.quinaryOps (SizeEight.interior 4)
    SizeSeven.quinaryProducts SizeEight.quinaryProducts (SizeEight.adjacent 4) (quartic 4)
    30 39 12 28 4 1 keys [11,10,9] inner (Joint.prepare 6 5 27) 4

theorem quinary_eq (keys inner : List Nat) :
    quinary keys inner = rows_8_5 keys 28 4 1 4 [11,10,9] inner := by
  simp only [quinary,rows_8_5,range_eq]

end Deferred

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
