module

public import GapSearch
public import ExactDiameters.InsertionPlans

/-! # Turning a middle word into the two lists of single insertions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

open Insertion

variable {m r : ℕ} {w : Word 2}

/-- Right-hand vectors are reversed within groups of five coordinates. -/
def place (right : Bool) (start : ℕ) (i : Fin 5) : ℕ :=
  start + if right then i.rev.val else i.val

def feature (right : Bool) (start : ℕ) (v : Fin r → ZMod m) (i : Fin 5) : ZMod m :=
  if h : place right start i < r then v ⟨_,h⟩ else 0

def triple (right : Bool) (u : Side m) (i : Fin 5) : ZMod m :=
  if h : i.val < 3 then
    let j : Fin 3 := ⟨_,h⟩
    if right then u j else u j.rev
  else 0

def bundle (v : Fin 5 → ℕ) := pack (v 0) (v 1) (v 2) (v 3) (v 4)

def encode (right : Bool) (u : Side m) (v : Fin r → ZMod m) : Piece where
  side := bundle (fun i => (triple right u i).val)
  lo := bundle (fun i => (feature right 0 v i).val)
  hi := bundle (fun i => (feature right 5 v i).val)

def bases (right : Bool) (s : Features w m 3) (t : Features w m r) : List Basis :=
  (List.finRange (w.length+1)).map fun i =>
    let u := s i
    let v := t i
    (encode right u v, encode right (-u) (-v))

def source (m : ℕ) (w : Word 2) : Source where
  cost := w.length
  left := bases false (suffixRow m w) (afterGap m w)
  right := bases true (prefixColumn m w) (beforeGap m w)

def middleKey (x : Middle m) : ℕ := x.1.val + m*(x.2.1.val + m*x.2.2.val)

/-- Ignoring a word can only make coverage harder. -/
def usable (m : ℕ) (w : Word 2) : Bool :=
  decide (rank w ≤ 10) && decide (w.length ≤ 4*q m)

def inputs (m : ℕ) (words : List (Word 2)) : Inputs :=
  (words.filter (usable m)).map fun w => (middleKey (entries m w),source m w)

def verify (m split : ℕ) (words : List (Word 2)) : Bool :=
  words.all (usable m) && check m split (inputs m words)

end UnitriangularModularDiameter.Exact.GapSearch
