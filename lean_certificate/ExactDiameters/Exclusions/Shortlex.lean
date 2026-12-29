module

public import ExactDiameters.Symmetry
public import FixedModulusDiameter.Records

/-! # Choosing a shortest representative for finite exclusions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Shortlex

open FixedModulus FixedModulus.Binary

set_option autoImplicit false

variable {d m : ℕ}

theorem suffices_admissible {g : Unitriangular d m} {k : ℕ}
    (h : ∀ w : Word d, w.eval m = g → Admissible m w → w.length ≤ k → False) :
    Excludes g k := by
  intro v hv
  by_contra! hl
  have wf := InvImage.wf (fun w : Word d => w.map Prod.fst)
    (List.Shortlex.wf wellFounded_lt)
  obtain ⟨w, hw, hmin⟩ := wf.has_min {w | w.eval m = g} ⟨v, hv⟩
  change w.eval m = g at hw
  have ha : Admissible m w :=
    (admissible_iff w).mpr fun z hz => hmin z (hz.trans hw)
  exact h w hw ha ((ha v (hv.trans hw.symm)).1.trans hl)

/-- Every equal-length representative of this suffix avoids the masked colors
in its first position. This form of the invariant permits commuting a letter
past any number of previous letters. -/
def Avoids (m : ℕ) (w : Word d) (mask : ℕ) : Prop :=
  ∀ (i : Fin d) (a : ℤˣ) (v : Word d), mask.testBit i.val = true →
    Word.eval ((i,a)::v) m = w.eval m → v.length + 1 = w.length → False

theorem avoid_commuting {m mask : ℕ} {j i : Fin d} {a t : ℤˣ} {w v : Word d}
    (h : Admissible m ((j,a)::w)) (hm : Avoids m ((j,a)::w) mask)
    (hb : i.val + 1 < j.val ∨ (j.val + 1 < i.val ∧ mask.testBit i.val = true))
    (he : Word.eval ((i,t)::v) m = w.eval m) (hl : v.length + 1 = w.length) : False := by
  have hv : Word.eval ((j,a)::(i,t)::v) m = Word.eval ((j,a)::w) m :=
    congrArg (fun z => generator m j ^ (a : ℤ) * z) he
  have hc (hf : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
      Word.eval ((i,t)::(j,a)::v) m = Word.eval ((j,a)::w) m := by
    refine Eq.trans ?_ hv
    simp only [Word.eval, List.map_cons, List.prod_cons, ← mul_assoc]
    rcases hf with h' | h'
    · rw [(commute_far j i h' _ _).eq]
    · rw [(commute_far i j h' _ _).eq]
  rcases hb with hsmall | ⟨hfar,hbit⟩
  · exact ((admissible_iff _).mp h _ (hc (.inl (by omega))))
      (List.Shortlex.of_lex (by simp [hl]) (List.Lex.rel (show i < j by omega)))
  · exact hm i t ((j,a)::v) hbit (hc (.inr hfar)) (by simp [hl])

/-- Only the immediately preceding color needs a sign restriction. -/
def Reduced (w : Word d) (last : ℕ) (prev : ℤˣ) : Prop :=
  ∀ (i : Fin d) (a : ℤˣ) (v : Word d), w = (i,a)::v → last = i.val → prev = a

theorem reduced_tail {j : Fin d} {a : ℤˣ} {w : Word d}
    (h : Admissible m ((j,a)::w)) : Reduced w j.val a := by
  rintro i t v rfl hj
  obtain rfl : j = i := Fin.ext hj
  by_contra ht
  have he : (a : ℤ) = -(t : ℤ) := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;> first | decide | exact (ht rfl).elim
  have hv : Word.eval ((j,a)::(j,t)::v) m = v.eval m := by
    change generator _ j ^ (a : ℤ) * (generator _ j ^ (t : ℤ) * v.eval _) = _
    rw [he, zpow_neg, inv_mul_cancel_left]
  have := (h v hv.symm).1
  simp at this

def forbid (mask j : ℕ) : ℕ :=
  ((2^j - 1) >>> 1) ||| ((mask >>> (j+2)) <<< (j+2))

theorem mask_tail {j : Fin d} {a : ℤˣ} {w : Word d} {mask : ℕ}
    (h : Admissible m ((j,a)::w)) (hm : Avoids m ((j,a)::w) mask) :
    Avoids m w (forbid mask j.val) := by
  intro i t v hb he hl
  simp only [forbid, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  refine avoid_commuting h hm ?_ he hl
  rcases hb with hs | ⟨hf,ht⟩
  · exact .inl (by omega)
  · refine .inr ⟨by omega, ?_⟩
    convert ht using 2
    omega

end UnitriangularModularDiameter.Exact.Shortlex
