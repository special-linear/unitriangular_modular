module

/-! # Parallel verification of finite intervals

The arguments of the combining function are evaluated before it
waits for the worker. A worker checks its entire assigned interval. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Slices

set_option autoImplicit false

@[noinline] def both (a : Task Bool) (b : Bool) : Bool := b && a.get

def serial (p : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | i+1 => p (start+i) && serial p start i

def all (p : Nat → Bool) (start n : Nat) : Nat → Bool
  | 0 => serial p start n
  | d+1 =>
    let half := n/2
    let a := Task.spawn fun _ => all p start half d
    both a (all p (start+half) (n-half) d)

theorem serial_spec {p : Nat → Bool} {s n : Nat} (h : serial p s n = true)
    (i : Nat) (lo : s ≤ i) (hi : i < s+n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [serial, Bool.and_eq_true] at h
    by_cases he : i = s+n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

theorem spec {p : Nat → Bool} {s n d : Nat} (h : all p s n d = true)
    (i : Nat) (lo : s ≤ i) (hi : i < s+n) : p i = true := by
  induction d generalizing s n with
  | zero =>
    rw [all] at h
    exact serial_spec h i lo hi
  | succ d ih =>
    rw [all, both, Bool.and_eq_true] at h
    by_cases hlt : i < s + n / 2
    · exact ih h.2 lo hlt
    · exact ih h.1 (by omega) (by omega)

end UnitriangularModularDiameter.Exact.Slices
