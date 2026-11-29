module

public import UnitriangularModularDiameter.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat

/-! # Selectors and their inventories (§1.1 and Lemma 5) -/

@[expose] public section

namespace UnitriangularModularDiameter

set_option autoImplicit false

variable {d m C : ℕ}

/-- A selector indexed by a type with baseline 0 and with specified root parameters. -/
structure IsSelector {ι : Type*} [Zero ι] (r : Root d) (parameter : ι → ZMod m)
    (A : ι → Word d) : Prop where
  literal : ∀ u, (A u).literalInventory = (A 0).literalInventory
  displacement : ∀ u, (A u).eval m * ((A 0).eval m)⁻¹ = rootElement r (parameter u)

def IsPositiveSelector {ι : Type*} [Zero ι] (r : Root d) (parameter : ι → ZMod m)
    (A : ι → Word d) : Prop :=
  IsSelector r parameter A ∧ ∀ u, (A u).Positive

/-- Definition 3. The indices represent the integers 0 through C, inclusive. -/
def IsCapacitySelector (m : ℕ) (r : Root d) (A : Fin (C + 1) → Word d) : Prop :=
  IsPositiveSelector r (fun u => (u.val : ZMod m)) A

/-- Definition 5. The displacement at u is the transvection with parameter t * u. -/
def IsMultiplierSelector (m : ℕ) (r : Root d) (t : ℕ) (A : Fin (C + 1) → Word d) :
    Prop :=
  IsPositiveSelector r (fun u => (t : ZMod m) * (u.val : ZMod m)) A

def Adjacent.inventory (p : Adjacent d) (a b : ℕ) (c : Fin d) : ℕ :=
  if c = p.first then a else if c = p.second then b else 0

abbrev InventoryVector := Fin 3 → ℕ

def Triple.colors (t : Triple d) : Finset (Fin d) := Finset.univ.image t.color

def Triple.inventory (t : Triple d) (v : InventoryVector) (c : Fin d) : ℕ :=
  ∑ k : Fin 3, if t.color k = c then v k else 0

/-- Lemma 1. Positivity makes the literal inventory equal to the net inventory. -/
theorem lemma1 (p : Adjacent d) (a b C : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (_hC : C ≤ a * b) :
    ∃ A : Fin (C + 1) → Word d,
      IsCapacitySelector m p.root A ∧ (A 0).literalInventory = p.inventory a b ∧
        ∀ u c, (A u).netInventory c = (p.inventory a b c : ℤ) := by
  sorry

def binaryInventoryAdmissible (C : ℕ) (v : ℕ × ℕ) : Prop :=
  if C = 0 then v = (0, 0) else 0 < v.1 ∧ 0 < v.2 ∧ C ≤ v.1 * v.2

def paretoFrontier {α : Type*} [LE α] [DecidableRel (fun a b : α => a ≤ b)]
    (candidates : Finset α) : Finset α :=
  candidates.filter fun v => ∀ w ∈ candidates, w ≤ v → v ≤ w

/-- Definition 4. The finite set B(C) of coordinate-wise minimal binary inventories. -/
def binaryInventories (C : ℕ) : Finset (ℕ × ℕ) :=
  if C = 0 then {(0, 0)}
  else
    paretoFrontier (((Finset.Icc 1 C).product (Finset.Icc 1 C)).filter
      fun v => C ≤ v.1 * v.2)

theorem binaryInventories_spec (C : ℕ) (v : ℕ × ℕ) :
    v ∈ binaryInventories C ↔ Minimal (binaryInventoryAdmissible C) v := by
  sorry

theorem binaryInventory_bounds (v : ℕ × ℕ) (_hv : v ∈ binaryInventories C) :
    v.1 ≤ C ∧ v.2 ≤ C := by
  sorry

def reverseParameter (u : Fin (C + 1)) : Fin (C + 1) :=
  ⟨C - u.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

def rightLift (t : Triple d) (s : ℕ) (A : Fin (C + 1) → Word d)
    (u : Fin (C + 1)) : Word d :=
  A u ++ Word.positiveRun (t.color 2) s ++ A (reverseParameter u)

def leftLift (t : Triple d) (s : ℕ) (A : Fin (C + 1) → Word d)
    (u : Fin (C + 1)) : Word d :=
  A (reverseParameter u) ++ Word.positiveRun t.val s ++ A u

/-- Lemma 2. Lift on the right by the third color. -/
theorem lemma2 (t : Triple d) (s a b : ℕ) (A : Fin (C + 1) → Word d) (_hs : 1 ≤ s)
    (_hA : IsCapacitySelector m t.firstPair.root A)
    (_hInventory : (A 0).literalInventory = t.firstPair.inventory a b) :
    IsMultiplierSelector m t.root s (rightLift t s A) ∧
      (rightLift t s A 0).literalInventory = t.inventory ![2 * a, 2 * b, s] := by
  sorry

/-- Remark 2. Lift on the left by the first color. -/
theorem remark2 (t : Triple d) (s a b : ℕ) (A : Fin (C + 1) → Word d) (_hs : 1 ≤ s)
    (_hA : IsCapacitySelector m t.lastPair.root A)
    (_hInventory : (A 0).literalInventory = t.lastPair.inventory b a) :
    IsMultiplierSelector m t.root s (leftLift t s A) ∧
      (leftLift t s A 0).literalInventory = t.inventory ![s, 2 * b, 2 * a] := by
  sorry

def combinedWord {M s : ℕ} (hs : 0 < s) (P : Fin (M / s + 1) → Word d)
    (Q : Fin (s - 1 + 1) → Word d) (u : Fin (M + 1)) : Word d :=
  let high := P ⟨u.val / s, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ u.isLt))⟩
  if 1 < s then
    high ++ Q ⟨u.val % s, by
      have := Nat.mod_lt u.val hs
      omega⟩
  else high

/-- Corollary 1. Combine the high and low digits to obtain a height-three selector. -/
theorem corollary1 (t : Triple d) {M s : ℕ} (hs : 0 < s) (_hsM : s ≤ M)
    (P : Fin (M / s + 1) → Word d) (Q : Fin (s - 1 + 1) → Word d)
    (_hP : IsMultiplierSelector m t.root s P)
    (_hQ : IsCapacitySelector m t.root Q)
    (_hPColors : ∀ u, (P u).SupportedOn t.colors)
    (_hQColors : ∀ u, (Q u).SupportedOn t.colors) :
    IsCapacitySelector m t.root (combinedWord hs P Q) := by
  sorry

inductive LiftDirection where
  | right
  | left
  deriving DecidableEq

/-- The four inventory vectors following Corollary 1. -/
def combinedInventory (s : ℕ) (ab pr : ℕ × ℕ)
    (high low : LiftDirection) : InventoryVector :=
  let (a, b) := ab
  let (p, r) := pr
  let extra := if 1 < s then 1 else 0
  match high, low with
  | .right, .right => ![2 * (a + p), 2 * (b + r), s + extra]
  | .right, .left => ![2 * a + extra, 2 * (b + r), s + 2 * p]
  | .left, .right => ![s + 2 * p, 2 * (b + r), 2 * a + extra]
  | .left, .left => ![s + extra, 2 * (b + r), 2 * (a + p)]

/-- The inventory construction also works for admissible pairs outside B(C). -/
theorem corollary1_inventory (t : Triple d) (M s : ℕ) (ab pr : ℕ × ℕ)
    (high low : LiftDirection) (_hs : 1 ≤ s) (_hsM : s ≤ M)
    (_hab : binaryInventoryAdmissible (M / s) ab)
    (_hpr : binaryInventoryAdmissible (s - 1) pr) :
    ∃ A : Fin (M + 1) → Word d,
      IsCapacitySelector m t.root A ∧
        (A 0).literalInventory = t.inventory (combinedInventory s ab pr high low) := by
  sorry

def candidateInventories (M : ℕ) : Finset InventoryVector :=
  (Finset.Icc 1 M).biUnion fun s =>
    (binaryInventories (M / s)).biUnion fun ab =>
      (binaryInventories (s - 1)).biUnion fun pr =>
        {combinedInventory s ab pr .right .right, combinedInventory s ab pr .right .left,
          combinedInventory s ab pr .left .right, combinedInventory s ab pr .left .left}

/-- The set P₃(M) defined after Corollary 1. -/
def paretoInventories (M : ℕ) : Finset InventoryVector :=
  paretoFrontier (candidateInventories M)

theorem paretoInventory_selector (t : Triple d) (M : ℕ) (v : InventoryVector)
    (_hv : v ∈ paretoInventories M) :
    ∃ A : Fin (M + 1) → Word d,
      IsCapacitySelector m t.root A ∧ (A 0).literalInventory = t.inventory v := by
  sorry

def Root.signMultiplier (r : Root d) (signs : Fin d → ℤˣ) : ℤˣ :=
  ∏ c ∈ r.colors, signs c

/-- The diagonal entries are successive products of the color signs. -/
def signDiagonal (m : ℕ) (signs : Fin d → ℤˣ) : SquareMatrix d m :=
  Matrix.diagonal fun i =>
    (↑(∏ c ∈ Finset.univ.filter (fun c : Fin d => c.val < i.val), signs c) : ℤ)

theorem sign_conjugation (signs : Fin d → ℤˣ) :
    ∃ φ : MulAut (Unitriangular d m),
      (∀ g, matrix (φ g) = signDiagonal m signs * matrix g * signDiagonal m signs) ∧
      ∀ (r : Root d) (a : ZMod m),
        φ (rootElement r a) = rootElement r (((r.signMultiplier signs : ℤ) : ZMod m) * a) := by
  sorry

/-- Lemma 5. Fixed color signs preserve the inventory and multiply the displacement. -/
theorem lemma5 {ι : Type*} [Zero ι] (r : Root d) (parameter : ι → ZMod m)
    (A : ι → Word d) (_hA : IsPositiveSelector r parameter A) (signs : Fin d → ℤˣ) :
    IsSelector r (fun u => ((r.signMultiplier signs : ℤ) : ZMod m) * parameter u)
        (fun u => (A u).changeSigns signs) ∧
      ∀ u c, ((A u).changeSigns signs).literalInventory c = (A 0).literalInventory c ∧
        ((A u).changeSigns signs).netInventory c =
          (signs c : ℤ) * ((A 0).literalInventory c : ℤ) := by
  sorry

/-- Reindexing by the inverse sign gives parameter u for a family on all residues. -/
theorem signed_selector_reindex (r : Root d) (A : ZMod m → Word d)
    (_hA : IsPositiveSelector r id A) (signs : Fin d → ℤˣ) :
    ∃ e : ZMod m ≃ ZMod m, e 0 = 0 ∧
      IsSelector r id (fun u => (A (e u)).changeSigns signs) := by
  sorry

end UnitriangularModularDiameter
