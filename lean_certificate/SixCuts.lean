module

public import SixRelay

/-! # Additional paths for clearing a six-row matrix

When shortest paths leave expensive residuals, try a first move of our
choice and then a shortest path. Store the different effects only once.
All estimates use the actual costs and the checked effect on the column. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Deep

set_option autoImplicit false

open Direct
variable {q : Nat}

structure Cut (q : Nat) where
  clear : E q
  cost : Nat
  deriving Inhabited

def put (l : List (Cut q)) (u : Cut q) :=
  if l.any (fun v => v.clear == u.clear && decide (v.cost ≤ u.cost)) then l else u :: l

def paths (ps : Plans q) (a : ByteArray) (n v : Nat) :=
  let p := get ps v
  let ws := steps.flatMap fun i =>
    let t := get ps (next q v i)
    [i :: t.first,i :: t.last]
  p.first :: p.last :: ws ++ ((List.range n).map fun i =>
    trial q a v (101119*(i+1)) p.first.length)

def compile (q v : Nat) (ws : List Path) : List (Cut q) :=
  ws.foldl (fun l w =>
    let t := run q w
    if col (mul t (column q v)) == 0 then put l ⟨t,w.length⟩ else l) []

abbrev Cuts (q : Nat) := Vector (List (Cut q)) (count q)

def cuts (ps : Plans q) (rad n : Nat) : Cuts q :=
  let a := radii q rad
  Vector.ofFn fun i => compile q i.val (paths ps a n i.val)

def clear (xs : Cuts q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) :=
  (atN xs (col g)).any fun u => decide (price c a u.clear g + u.cost ≤ budget)

def roll (g : E q) (i : Step) := mirror (move (mirror g) i)

def shift (xs : Cuts q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) :=
  clear xs c a budget g || (decide (0 < budget) &&
    (clear xs c a (budget-1) (roll g (0,false)) || clear xs c a (budget-1) (roll g (0,true))))

def extra (xs : Cuts q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) :=
  shift xs c a budget g ||
    (decide (1 < budget) && [(0,false),(0,true),(1,false),(1,true)].any fun i =>
      clear xs c a (budget-2) (roll (roll g i) (0,false)) ||
        clear xs c a (budget-2) (roll (roll g i) (0,true)))

def sweep (xs : Cuts q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) :=
  extra xs c a budget g || extra xs c a budget (mirror g) ||
  (let z := inv g
   extra xs c a budget z || extra xs c a budget (mirror z))

end UnitriangularModularDiameter.Exact.FoldedSix.Deep
