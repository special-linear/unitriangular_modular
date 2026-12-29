module

public import BinaryGuide

/-! # Testing three boundary costs for families of two-sided lifts -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Families

/-- Each plan supplies the last column of its inverse, the first row
read in reverse order and the actions of two matrices on columns.
The action on rows uses the reflected inverse matrix. -/
structure Rule (α : Type) where
  size : Nat
  price : W → Nat
  tail : α → W
  head : α → W
  shift : α → W → W
  adjust : α → W → W

variable {α : Type} (m : Rule α)

abbrev Grouped (α : Type) := List (α × List α)

structure Packet (α : Type) where
  right : α
  place : Nat
  left : List α

def number : Nat → Grouped α → List (Packet α)
  | _, [] => []
  | i, r::l => ⟨r.1,i,r.2⟩ :: number (i+1) l

def bits {β : Type} (p : β → Bool) (slot : β → Nat) (l : List β) :=
  l.foldl (fun u x => if p x then u ||| (1 <<< slot x) else u) 0

def switches (g : α → W → W) (t : Nat) (l : List (Packet α)) (x : W) :=
  bits (fun r => decide (t ≤ m.price (g r.right x))) Packet.place l

structure Item (α : Type) where
  x : α
  y : α
  place : Nat
  adjust : W → W

structure Row (α : Type) where
  tail : W
  head : W
  mask : Nat
  items : List (Item α)

def entries (l : List (Packet α)) :=
  l.flatMap fun p => p.left.map fun x => Item.mk x p.right p.place (m.adjust x)

def tag (i : Item α) := (m.tail i.x, m.head i.x)

def grouped (l : List (Item α)) :=
  ((l.map (tag m)).eraseDups).map fun v =>
     (v,l.filter fun i => tag m i == v)

def restrictRow (t : Nat) (j : W) (v : (W × W) × List (Item α)) : Row α :=
  let l := v.2.filter fun x => decide (t ≤ m.price (x.adjust j))
  ⟨v.1.1,v.1.2,bits (fun _ => true) Item.place l,l⟩

/-- The order on the short right factors is shared by all three masks. -/
structure Catalog (α : Type) where
  ready : Bool
  col : Array Nat
  row : Array Nat
  keep : Array (List (Row α))

def build (t : Nat) (ls : Grouped α) : Catalog α :=
  let l := number 0 ls
  let gs := grouped m (entries m l)
  ⟨l.all (fun r => m.head r.right == 0),
    Array.ofFn (n := m.size) fun i => switches m m.shift t l i.val.toUInt64,
    Array.ofFn (n := m.size) fun i => switches m m.adjust t l i.val.toUInt64,
    Array.ofFn (n := m.size) fun i =>
      ((gs.map (restrictRow m t i.val.toUInt64)).filter (fun r => r.mask != 0))⟩

def launch (ds : Catalog α) (back : W) (pull push : W → W) (f : α → α → Bool) :=
  ds.ready && ds.keep[back.toNat]!.all fun r =>
    let hit := r.mask &&& ds.col[(pull r.tail).toNat]! &&& ds.row[(push r.head).toNat]!
    hit == 0 || r.items.all fun i => !hit.testBit i.place || f i.x i.y

end Families

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
