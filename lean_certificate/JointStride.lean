module

public import JointProduct

/-! # Interleaving the indices of the middle squares -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

/-- The order comparison in a slice accepts more orientations near
the start of the index. Distribute these indices over all workers. -/
def scatter (p : Nat → Bool) (n : Nat) :=
  Slices.all (fun s =>
    Slices.serial (fun i => decide (n ≤ 8*i+s) || p (8*i+s)) 0 ((n+7)/8)) 0 8 3

private theorem serial_true {p : Nat → Bool} {s n : Nat}
    (h : ∀ i, s ≤ i → i < s+n → p i = true) : Slices.serial p s n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Slices.serial,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i hi hj => h i hi (by omega))⟩

private theorem all_true {p : Nat → Bool} {s n d : Nat}
    (h : ∀ i, s ≤ i → i < s+n → p i = true) : Slices.all p s n d = true := by
  induction d generalizing s n with
  | zero => exact serial_true h
  | succ d ih =>
    rw [Slices.all,Slices.both,Bool.and_eq_true]
    exact ⟨ih (fun i hi hj => h i (by omega) (by omega)),
      ih (fun i hi hj => h i hi (by omega))⟩

theorem scatter_sound {p : Nat → Bool} {n d : Nat}
    (h : scatter p n = true) : Slices.all p 0 n d = true := by
  apply all_true
  intro i _ hi
  have hh := Slices.spec h (i%8) (by omega) (by omega)
  have he := Slices.serial_spec hh (i/8) (by omega) (by omega)
  rw [show 8*(i/8)+i%8 = i by omega,Bool.or_eq_true,decide_eq_true_eq] at he
  exact he.resolve_left (by omega)

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
