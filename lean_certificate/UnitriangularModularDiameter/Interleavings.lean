module

public import UnitriangularModularDiameter.Basic
public import Mathlib.Data.Int.ModEq

/-! # The first two superdiagonals (§1.4) -/

@[expose] public section

namespace UnitriangularModularDiameter

set_option autoImplicit false

variable {d m : ℕ}

def AdmissibleCounts (T : ℕ) (a : ℤ) : Prop :=
  a.natAbs ≤ T ∧ Int.ModEq 2 (T : ℤ) a

theorem color_list_exists_iff (c : Fin d) (T : ℕ) (a : ℤ) :
    (∃ L : Word d, L.SupportedOn {c} ∧ L.length = T ∧ L.netInventory c = a) ↔
      AdmissibleCounts T a := by
  sorry

/-- Equations (7)–(8). The majority sign comes first. -/
def orderedLetters (c : Fin d) (T : ℕ) (a : ℤ) : Word d :=
  let η : ℤˣ := if 0 ≤ a then 1 else -1
  List.replicate ((T + a.natAbs) / 2) (c, η) ++
    List.replicate ((T - a.natAbs) / 2) (c, -η)

theorem orderedLetters_counts (c : Fin d) (T : ℕ) (a : ℤ) (_h : AdmissibleCounts T a) :
    (orderedLetters c T a).SupportedOn {c} ∧
    (orderedLetters c T a).length = T ∧ (orderedLetters c T a).netInventory c = a := by
  sorry

def IsInterleaving (p : Adjacent d) (L : Fin d → Word d) (w : Word d) : Prop :=
  w.SupportedOn p.colors ∧ w.project {p.first} = L p.first ∧ w.project {p.second} = L p.second

def interleavingSpanNumerator (p : Adjacent d) (T : Fin d → ℕ) (a : Fin d → ℤ) : ℕ :=
  T p.first * T p.second + (a p.first * a p.second).natAbs

/-- Lemma 7. The interval includes both endpoints. -/
theorem lemma7 (p : Adjacent d) (T : Fin d → ℕ) (a : Fin d → ℤ)
    (_hFirst : AdmissibleCounts (T p.first) (a p.first))
    (_hSecond : AdmissibleCounts (T p.second) (a p.second)) :
    ∃ low : ℤ,
      ∀ z ∈ Set.Icc low (low + (interleavingSpanNumerator p T a / 2 : ℕ)),
        ∃ w : Word d,
          IsInterleaving p (fun c => orderedLetters c (T c) (a c)) w ∧
            w.pairInventory p = z := by
  sorry

theorem lemma7_mod (p : Adjacent d) (T : Fin d → ℕ) (a : Fin d → ℤ) (_hm : 0 < m)
    (_hFirst : AdmissibleCounts (T p.first) (a p.first))
    (_hSecond : AdmissibleCounts (T p.second) (a p.second))
    (_hSpan : 2 * (m - 1) ≤ interleavingSpanNumerator p T a) (b : ZMod m) :
    ∃ w : Word d,
      IsInterleaving p (fun c => orderedLetters c (T c) (a c)) w ∧
        (w.pairInventory p : ZMod m) = b := by
  sorry

/-- Lemma 8. Every adjacent projection can be realized simultaneously. -/
theorem lemma8 (L : Fin d → Word d) (W : Adjacent d → Word d)
    (_hL : ∀ c, (L c).SupportedOn {c}) (_hW : ∀ p, IsInterleaving p L (W p)) :
    ∃ w : Word d, (∀ c, w.project {c} = L c) ∧ ∀ p, w.project p.colors = W p := by
  sorry

/-- Corollary 3. Prescribe inventories and all second-superdiagonal entries. -/
theorem corollary3 (T : Fin d → ℕ) (a : Fin d → ℤ) (_hm : 0 < m)
    (_hCounts : ∀ c, AdmissibleCounts (T c) (a c))
    (_hSpan : ∀ p, 2 * (m - 1) ≤ interleavingSpanNumerator p T a)
    (b : Adjacent d → ZMod m) :
    ∃ w : Word d,
      w.literalInventory = T ∧ w.netInventory = a ∧ secondSuperdiagonal (w.eval m) = b := by
  sorry

theorem first_two_superdiagonals_mul (g h : Unitriangular d m) :
    (∀ c, firstSuperdiagonal (g * h) c = firstSuperdiagonal g c + firstSuperdiagonal h c) ∧
    ∀ p, secondSuperdiagonal (g * h) p =
      secondSuperdiagonal h p + firstSuperdiagonal g p.first * firstSuperdiagonal h p.second +
        secondSuperdiagonal g p := by
  sorry

theorem equal_first_two_superdiagonals_iff (g h : Unitriangular d m) :
    (firstSuperdiagonal g = firstSuperdiagonal h ∧
        secondSuperdiagonal g = secondSuperdiagonal h) ↔
      g * h⁻¹ ∈ heightSubgroup d m 3 := by
  sorry

end UnitriangularModularDiameter
