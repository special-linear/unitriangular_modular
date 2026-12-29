module

public import ExactDiameters.Common.SliceBounds
public import BinaryIntervals

/-! # Reassembling the independent binary checks -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Intervals

private theorem aggregate {p : Batch} {n w c k layers : Nat}
    (hn : 0 < n) (hw : 0 < w) (hc : w * c = n) (hk : k * 257 % n = 1)
    (h : ∀ j, j < c → part p n w layers j = true) :
    Slices.all p.test 0 n layers = true := by
  apply Slices.of_points
  intro i _ hi
  rw [Nat.zero_add] at hi
  let x := i * k % n
  have hx : x < n := Nat.mod_lt _ hn
  have hj : x / w < c := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm,hc]; exact hx)
  have hlo : (x / w)*w ≤ x := Nat.div_mul_le_self x w
  have hhi : x < (x / w)*w+w := by
    have hr := Nat.mod_lt x hw
    have he := Nat.mod_add_div x w
    rw [Nat.mul_comm]
    omega
  have he : x * 257 % n = i := by
    unfold x
    rw [Nat.mod_mul_mod,Nat.mul_assoc,← Nat.mul_mod_mod i (k * 257) n,hk,Nat.mul_one,Nat.mod_eq_of_lt hi]
  have ok := Slices.spec (p := fun v => p.test (v * 257 % n)) (s := x / w * w) (n := w)
    (d := layers) (h (x/w) hj) x hlo hhi
  change p.test (x * 257 % n) = true at ok
  rwa [he] at ok

theorem all28_1 {p : Batch} {layers : Nat}
    (h0 : part p 268435456 268435456 layers 0 = true) :
    Slices.all p.test 0 268435456 layers = true := by
  apply aggregate (c := 1) (w := 268435456) (k := 4278255361) (by decide)
    (by decide) (by decide) (by decide)
  intro j hj
  have he : j = 0 := by omega
  subst j
  exact h0

theorem all28_2 {p : Batch} {layers : Nat}
    (h0 : part p 268435456 134217728 layers 0 = true)
    (h1 : part p 268435456 134217728 layers 1 = true) :
    Slices.all p.test 0 268435456 layers = true := by
  apply aggregate (c := 2) (w := 134217728) (k := 4278255361) (by decide)
    (by decide) (by decide) (by decide)
  intro j hj
  have he : j = 0 ∨ j = 1 := by omega
  rcases he with rfl|rfl
  · exact h0
  · exact h1

theorem all28_4 {p : Batch} {layers : Nat}
    (h0 : part p 268435456 67108864 layers 0 = true)
    (h1 : part p 268435456 67108864 layers 1 = true)
    (h2 : part p 268435456 67108864 layers 2 = true)
    (h3 : part p 268435456 67108864 layers 3 = true) :
    Slices.all p.test 0 268435456 layers = true := by
  apply aggregate (c := 4) (w := 67108864) (k := 4278255361) (by decide)
    (by decide) (by decide) (by decide)
  intro j hj
  have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem all36_8 {p : Batch} {layers : Nat}
    (h0 : part p 68719476736 8589934592 layers 0 = true)
    (h1 : part p 68719476736 8589934592 layers 1 = true)
    (h2 : part p 68719476736 8589934592 layers 2 = true)
    (h3 : part p 68719476736 8589934592 layers 3 = true)
    (h4 : part p 68719476736 8589934592 layers 4 = true)
    (h5 : part p 68719476736 8589934592 layers 5 = true)
    (h6 : part p 68719476736 8589934592 layers 6 = true)
    (h7 : part p 68719476736 8589934592 layers 7 = true) :
    Slices.all p.test 0 68719476736 layers = true := by
  apply aggregate (c := 8) (w := 8589934592) (k := 4278255361) (by decide)
    (by decide) (by decide) (by decide)
  intro j hj
  have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem advance {a : ByteArray} {keys ts : List Nat} {b : Tests} {t u m d layers : Nat}
    (h : Slices.all (lifts a keys b t u m d ts).test 0 268435456 layers = true)
    (g : Slices.all (middle a keys b t u d).test 0 268435456 layers = true) :
    Stream.advance a keys b t u m d layers ts = true := by
  simp only [lifts] at h
  simp only [middle] at g
  simp only [Stream.advance,run9,Stream.inner,Bool.and_eq_true]
  exact ⟨h,g⟩

theorem outer {a : ByteArray} {keys : List Nat} {b : Tests} {t layers : Nat}
    (h : Slices.all (last a keys b t).test 0 68719476736 layers = true) :
    Stream.outer a keys b t layers = true := by
  simp only [last] at h
  exact h

end Intervals

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
