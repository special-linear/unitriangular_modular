module

public import FrameRelay

/-! # Column clearing with precomputed actions

The column of a product depends on the right factor only through its
last column. Once this effect is checked, the remaining length estimate
uses just the row and middle coordinates of the product. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q : Nat} {E : Type} (o : Ops k q E)

structure Arithmetic (E : Type) where
  row : E → E → Nat
  block : E → E → Nat
  col : E → E → Nat
  mul : E → E → E

def value (u : Arithmetic E) (c : Chart) (a : ByteArray) (b g : E) :=
  dist a (index c (u.block b g) (u.row b g))

abbrev Paths (k q : Nat) (E : Type) := Vector (List (Cut k E)) (count k q)

variable [BEq E]

def compress (l : List (Cut k E)) : List (Cut k E) :=
  l.foldr (fun u xs =>
    if xs.any (fun v => v.clear == u.clear && decide (v.cost ≤ u.cost)) then xs
    else u :: xs) []

def paths (ps : Plans k q E) (a : ByteArray) (radius n v : Nat) :=
  let p := get ps v
  let ws := p.word :: (suggestions o a radius v ++ ((List.range n).map fun i =>
    trial o a v (1237907 * (i+1)) radius))
  (compress (ws.map (cut o))).filter fun u => o.col (o.mul u.clear p.build) == 0

def choices (ps : Plans k q E) (radius n : Nat) : Paths k q E :=
  let a := radii o radius
  Vector.ofFn fun i => paths o ps a radius n i.val

def trim (w : Paths k q E) (n : Nat) : Paths k q E :=
  Vector.ofFn fun i => (atV w i.val).take n

abbrev Price (E : Type) := E → E → Nat

def cheap (w : Paths k q E) (price : Price E) (budget : Nat) (g : E) :=
  (atV w (o.col g)).any fun u => decide (price u.clear g + u.cost ≤ budget)

def quick (w : Paths k q E) (price : Price E) (budget : Nat) (g : E) :=
  cheap o w price budget (o.mirror g) ||
  (let u := o.inv g
   cheap o w price budget u || cheap o w price budget (o.mirror u)) ||
    cheap o w price budget g

def close (w : Paths k q E) (price : Price E) (budget : Nat) (g : E) : Nat → Bool
  | 0 => quick o w price budget g
  | d+1 => quick o w price budget g ||
    (decide (0 < budget) &&
      ((steps k).any (fun i => close w price (budget-1) (o.move g i) d) ||
       (steps k).any (fun i => close w price (budget-1) (o.move (o.mirror g) i) d)))

def delta (p : Lift k E) (r : Nat) := o.mul p.build (o.inv (o.join 0 r))

def visit (ps : Plans k q E) (u : Arithmetic E) (f : E → Bool) : Visit k E :=
  fun back p _ r =>
    let g := u.mul (delta o p r) back
    decide ((get ps (o.col (o.mirror g))).score < p.score) || f g

end UnitriangularModularDiameter.Exact.Frames.Relay
