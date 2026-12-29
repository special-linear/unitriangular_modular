module

public import ExactDiameters.Joint.JointCore
public import ExactDiameters.Frames.Transfer.InsideNine
public import ExactDiameters.Frames.Reduction.FrameSigns
import Mathlib.Tactic.Ring

/-! # Boundary vectors and the middle block in size 9 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

open Fin.CommRing Relay.Joint

set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 32768

variable {q : ℕ}

private theorem first_digit (x : R q) (y : ℕ) : pushDigit x y % (q+1) = x.val :=
  congrArg Fin.val (head_push x y)

private theorem tail_digit (x : R q) (y : ℕ) : pushDigit x y / (q+1) = y := drop_push x y

private theorem head_val (x : R q) : head (q := q) x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem short_head (x : R q) (y : ℕ) :
    SizeEight.head (q := q) (pushDigit x y) = x := head_push x y

private theorem short_drop (x : R q) (y : ℕ) :
    SizeEight.dropDigit q (pushDigit x y) = y := drop_push x y

private theorem short_push (x : R q) (y : ℕ) :
    SizeEight.pushDigit x y = pushDigit x y := rfl

/-- The non-corner entries of the first row and final column in the
identity product give the two vector actions. -/
private theorem ends (u y : E q) (hu : mul u y = zero) :
    -u.a01 = y.a01 ∧
    -u.a01 = y.a01 ∧
    -y.a18 + u.a12 * (-y.a28) + u.a13 * (-y.a38) + u.a14 * (-y.a48) + u.a15 * (-y.a58) + u.a16 * (-y.a68) + u.a17 * (-y.a78) = u.a18 ∧
    -u.a02 + (-u.a01) * y.a12 = y.a02 ∧
    -u.a02 + y.a12 * (-u.a01) = y.a02 ∧
    -y.a28 + u.a23 * (-y.a38) + u.a24 * (-y.a48) + u.a25 * (-y.a58) + u.a26 * (-y.a68) + u.a27 * (-y.a78) = u.a28 ∧
    -u.a03 + (-u.a01) * y.a13 + (-u.a02) * y.a23 = y.a03 ∧
    -u.a03 + y.a23 * (-u.a02) + y.a13 * (-u.a01) = y.a03 ∧
    -y.a38 + u.a34 * (-y.a48) + u.a35 * (-y.a58) + u.a36 * (-y.a68) + u.a37 * (-y.a78) = u.a38 ∧
    -u.a04 + (-u.a01) * y.a14 + (-u.a02) * y.a24 + (-u.a03) * y.a34 = y.a04 ∧
    -u.a04 + y.a34 * (-u.a03) + y.a24 * (-u.a02) + y.a14 * (-u.a01) = y.a04 ∧
    -y.a48 + u.a45 * (-y.a58) + u.a46 * (-y.a68) + u.a47 * (-y.a78) = u.a48 ∧
    -u.a05 + (-u.a01) * y.a15 + (-u.a02) * y.a25 + (-u.a03) * y.a35 + (-u.a04) * y.a45 = y.a05 ∧
    -u.a05 + y.a45 * (-u.a04) + y.a35 * (-u.a03) + y.a25 * (-u.a02) + y.a15 * (-u.a01) = y.a05 ∧
    -y.a58 + u.a56 * (-y.a68) + u.a57 * (-y.a78) = u.a58 ∧
    -u.a06 + (-u.a01) * y.a16 + (-u.a02) * y.a26 + (-u.a03) * y.a36 + (-u.a04) * y.a46 + (-u.a05) * y.a56 = y.a06 ∧
    -u.a06 + y.a56 * (-u.a05) + y.a46 * (-u.a04) + y.a36 * (-u.a03) + y.a26 * (-u.a02) + y.a16 * (-u.a01) = y.a06 ∧
    -y.a68 + u.a67 * (-y.a78) = u.a68 ∧
    -u.a07 + (-u.a01) * y.a17 + (-u.a02) * y.a27 + (-u.a03) * y.a37 + (-u.a04) * y.a47 + (-u.a05) * y.a57 + (-u.a06) * y.a67 = y.a07 ∧
    -u.a07 + y.a67 * (-u.a06) + y.a57 * (-u.a05) + y.a47 * (-u.a04) + y.a37 * (-u.a03) + y.a27 * (-u.a02) + y.a17 * (-u.a01) = y.a07 ∧
    -y.a78 = u.a78 := by
  have r1 : u.a01 + y.a01 = 0 := congrArg E.a01 hu
  have c1 : u.a18 + y.a18 + u.a12 * y.a28 + u.a13 * y.a38 + u.a14 * y.a48 + u.a15 * y.a58 + u.a16 * y.a68 + u.a17 * y.a78 = 0 := congrArg E.a18 hu
  have r2 : u.a02 + y.a02 + u.a01 * y.a12 = 0 := congrArg E.a02 hu
  have c2 : u.a28 + y.a28 + u.a23 * y.a38 + u.a24 * y.a48 + u.a25 * y.a58 + u.a26 * y.a68 + u.a27 * y.a78 = 0 := congrArg E.a28 hu
  have r3 : u.a03 + y.a03 + u.a01 * y.a13 + u.a02 * y.a23 = 0 := congrArg E.a03 hu
  have c3 : u.a38 + y.a38 + u.a34 * y.a48 + u.a35 * y.a58 + u.a36 * y.a68 + u.a37 * y.a78 = 0 := congrArg E.a38 hu
  have r4 : u.a04 + y.a04 + u.a01 * y.a14 + u.a02 * y.a24 + u.a03 * y.a34 = 0 := congrArg E.a04 hu
  have c4 : u.a48 + y.a48 + u.a45 * y.a58 + u.a46 * y.a68 + u.a47 * y.a78 = 0 := congrArg E.a48 hu
  have r5 : u.a05 + y.a05 + u.a01 * y.a15 + u.a02 * y.a25 + u.a03 * y.a35 + u.a04 * y.a45 = 0 := congrArg E.a05 hu
  have c5 : u.a58 + y.a58 + u.a56 * y.a68 + u.a57 * y.a78 = 0 := congrArg E.a58 hu
  have r6 : u.a06 + y.a06 + u.a01 * y.a16 + u.a02 * y.a26 + u.a03 * y.a36 + u.a04 * y.a46 + u.a05 * y.a56 = 0 := congrArg E.a06 hu
  have c6 : u.a68 + y.a68 + u.a67 * y.a78 = 0 := congrArg E.a68 hu
  have r7 : u.a07 + y.a07 + u.a01 * y.a17 + u.a02 * y.a27 + u.a03 * y.a37 + u.a04 * y.a47 + u.a05 * y.a57 + u.a06 * y.a67 = 0 := congrArg E.a07 hu
  have c7 : u.a78 + y.a78 = 0 := congrArg E.a78 hu
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      -u.a01 = y.a01 - (u.a01 + y.a01) := by ring
      _ = y.a01 := by rw [r1,sub_zero]
  · calc
      -u.a01 = y.a01 - (u.a01 + y.a01) := by ring
      _ = y.a01 := by rw [r1,sub_zero]
  · calc
      -y.a18 + u.a12 * (-y.a28) + u.a13 * (-y.a38) + u.a14 * (-y.a48) + u.a15 * (-y.a58) + u.a16 * (-y.a68) + u.a17 * (-y.a78) = u.a18 - (u.a18 + y.a18 + u.a12 * y.a28 + u.a13 * y.a38 + u.a14 * y.a48 + u.a15 * y.a58 + u.a16 * y.a68 + u.a17 * y.a78) := by ring
      _ = u.a18 := by rw [c1,sub_zero]
  · calc
      -u.a02 + (-u.a01) * y.a12 = y.a02 - (u.a02 + y.a02 + u.a01 * y.a12) := by ring
      _ = y.a02 := by rw [r2,sub_zero]
  · calc
      -u.a02 + y.a12 * (-u.a01) = y.a02 - (u.a02 + y.a02 + u.a01 * y.a12) := by ring
      _ = y.a02 := by rw [r2,sub_zero]
  · calc
      -y.a28 + u.a23 * (-y.a38) + u.a24 * (-y.a48) + u.a25 * (-y.a58) + u.a26 * (-y.a68) + u.a27 * (-y.a78) = u.a28 - (u.a28 + y.a28 + u.a23 * y.a38 + u.a24 * y.a48 + u.a25 * y.a58 + u.a26 * y.a68 + u.a27 * y.a78) := by ring
      _ = u.a28 := by rw [c2,sub_zero]
  · calc
      -u.a03 + (-u.a01) * y.a13 + (-u.a02) * y.a23 = y.a03 - (u.a03 + y.a03 + u.a01 * y.a13 + u.a02 * y.a23) := by ring
      _ = y.a03 := by rw [r3,sub_zero]
  · calc
      -u.a03 + y.a23 * (-u.a02) + y.a13 * (-u.a01) = y.a03 - (u.a03 + y.a03 + u.a01 * y.a13 + u.a02 * y.a23) := by ring
      _ = y.a03 := by rw [r3,sub_zero]
  · calc
      -y.a38 + u.a34 * (-y.a48) + u.a35 * (-y.a58) + u.a36 * (-y.a68) + u.a37 * (-y.a78) = u.a38 - (u.a38 + y.a38 + u.a34 * y.a48 + u.a35 * y.a58 + u.a36 * y.a68 + u.a37 * y.a78) := by ring
      _ = u.a38 := by rw [c3,sub_zero]
  · calc
      -u.a04 + (-u.a01) * y.a14 + (-u.a02) * y.a24 + (-u.a03) * y.a34 = y.a04 - (u.a04 + y.a04 + u.a01 * y.a14 + u.a02 * y.a24 + u.a03 * y.a34) := by ring
      _ = y.a04 := by rw [r4,sub_zero]
  · calc
      -u.a04 + y.a34 * (-u.a03) + y.a24 * (-u.a02) + y.a14 * (-u.a01) = y.a04 - (u.a04 + y.a04 + u.a01 * y.a14 + u.a02 * y.a24 + u.a03 * y.a34) := by ring
      _ = y.a04 := by rw [r4,sub_zero]
  · calc
      -y.a48 + u.a45 * (-y.a58) + u.a46 * (-y.a68) + u.a47 * (-y.a78) = u.a48 - (u.a48 + y.a48 + u.a45 * y.a58 + u.a46 * y.a68 + u.a47 * y.a78) := by ring
      _ = u.a48 := by rw [c4,sub_zero]
  · calc
      -u.a05 + (-u.a01) * y.a15 + (-u.a02) * y.a25 + (-u.a03) * y.a35 + (-u.a04) * y.a45 = y.a05 - (u.a05 + y.a05 + u.a01 * y.a15 + u.a02 * y.a25 + u.a03 * y.a35 + u.a04 * y.a45) := by ring
      _ = y.a05 := by rw [r5,sub_zero]
  · calc
      -u.a05 + y.a45 * (-u.a04) + y.a35 * (-u.a03) + y.a25 * (-u.a02) + y.a15 * (-u.a01) = y.a05 - (u.a05 + y.a05 + u.a01 * y.a15 + u.a02 * y.a25 + u.a03 * y.a35 + u.a04 * y.a45) := by ring
      _ = y.a05 := by rw [r5,sub_zero]
  · calc
      -y.a58 + u.a56 * (-y.a68) + u.a57 * (-y.a78) = u.a58 - (u.a58 + y.a58 + u.a56 * y.a68 + u.a57 * y.a78) := by ring
      _ = u.a58 := by rw [c5,sub_zero]
  · calc
      -u.a06 + (-u.a01) * y.a16 + (-u.a02) * y.a26 + (-u.a03) * y.a36 + (-u.a04) * y.a46 + (-u.a05) * y.a56 = y.a06 - (u.a06 + y.a06 + u.a01 * y.a16 + u.a02 * y.a26 + u.a03 * y.a36 + u.a04 * y.a46 + u.a05 * y.a56) := by ring
      _ = y.a06 := by rw [r6,sub_zero]
  · calc
      -u.a06 + y.a56 * (-u.a05) + y.a46 * (-u.a04) + y.a36 * (-u.a03) + y.a26 * (-u.a02) + y.a16 * (-u.a01) = y.a06 - (u.a06 + y.a06 + u.a01 * y.a16 + u.a02 * y.a26 + u.a03 * y.a36 + u.a04 * y.a46 + u.a05 * y.a56) := by ring
      _ = y.a06 := by rw [r6,sub_zero]
  · calc
      -y.a68 + u.a67 * (-y.a78) = u.a68 - (u.a68 + y.a68 + u.a67 * y.a78) := by ring
      _ = u.a68 := by rw [c6,sub_zero]
  · calc
      -u.a07 + (-u.a01) * y.a17 + (-u.a02) * y.a27 + (-u.a03) * y.a37 + (-u.a04) * y.a47 + (-u.a05) * y.a57 + (-u.a06) * y.a67 = y.a07 - (u.a07 + y.a07 + u.a01 * y.a17 + u.a02 * y.a27 + u.a03 * y.a37 + u.a04 * y.a47 + u.a05 * y.a57 + u.a06 * y.a67) := by ring
      _ = y.a07 := by rw [r7,sub_zero]
  · calc
      -u.a07 + y.a67 * (-u.a06) + y.a57 * (-u.a05) + y.a47 * (-u.a04) + y.a37 * (-u.a03) + y.a27 * (-u.a02) + y.a17 * (-u.a01) = y.a07 - (u.a07 + y.a07 + u.a01 * y.a17 + u.a02 * y.a27 + u.a03 * y.a37 + u.a04 * y.a47 + u.a05 * y.a57 + u.a06 * y.a67) := by ring
      _ = y.a07 := by rw [r7,sub_zero]
  · calc
      -y.a78 = u.a78 - (u.a78 + y.a78) := by ring
      _ = u.a78 := by rw [c7,sub_zero]

private theorem extract (g : E q) :
    (ops q).mul ((coordsNine q).build (point (ops q) g))
      ((interior q).frame 0 ((interior q).core g)) = g := by
  obtain ⟨r1,t1,c1,r2,t2,c2,r3,t3,c3,r4,t4,c4,r5,t5,c5,r6,t6,c6,r7,t7,c7⟩ := ends (inv g) g (cancel_value (model q) g)
  have hz : (head 0 : R q) = 0 := by rfl
  simp only [point,ops,coordsNine,interior,col,mirror,tail_digit,first_digit,
    head_val,head_push,drop_push,mul,hz,mul_zero,zero_mul,zero_add,add_zero]
  rw [r7,r6,r5,r4,r3,r2,r1]

private theorem inverse_core (y : E q) :
    (interior q).core ((ops q).inv y) = (SizeEight.ops q).inv ((interior q).core y) := by
  apply middle_inverse (SizeEight.model q) (model q) (w := interior q) (by rfl)
  intro x g
  simp [interior,ops,SizeEight.ops,mul,SizeEight.mul]

private theorem no_flip (y : E q) : (ops q).flip 0 y = y := by
  simp only [ops,flip,sign,show (0 : ℕ).testBit 0 = false from rfl,
      show (0 : ℕ).testBit 1 = false from rfl,
      show (0 : ℕ).testBit 2 = false from rfl,
      show (0 : ℕ).testBit 3 = false from rfl,
      show (0 : ℕ).testBit 4 = false from rfl,
      show (0 : ℕ).testBit 5 = false from rfl,
      show (0 : ℕ).testBit 6 = false from rfl,
      show (0 : ℕ).testBit 7 = false from rfl,
    Bool.false_eq_true,ite_false,one_mul,mul_one]

private theorem opposite_column (y : E q) :
    (point (ops q) ((ops q).flip 254 y)).v =
      (SizeEight.ops q).col ((coordsNine q).negate (point (ops q) y).v) := by
  simp only [point,ops,SizeEight.ops,coordsNine,col,SizeEight.col,tail_digit,short_head,short_drop,short_push,
    flip,sign,show (254 : ℕ).testBit 1 = true from rfl,
      show (254 : ℕ).testBit 2 = true from rfl,
      show (254 : ℕ).testBit 3 = true from rfl,
      show (254 : ℕ).testBit 4 = true from rfl,
      show (254 : ℕ).testBit 5 = true from rfl,
      show (254 : ℕ).testBit 6 = true from rfl,
      show (254 : ℕ).testBit 7 = true from rfl,
    ite_true,neg_one_mul]

theorem joint_laws (q : ℕ) : Laws (SizeEight.ops q) (ops q) (interior q) (coordsNine q) where
  decompose := extract
  inverse := inverse_core
  reflect := by intro y; rfl
  signed := by
    intro i hi y
    have he : ∀ t : Fin 128,
        (2*t.val).testBit 1 = t.val.testBit 0 ∧
        (2*t.val).testBit 2 = t.val.testBit 1 ∧
        (2*t.val).testBit 3 = t.val.testBit 2 ∧
        (2*t.val).testBit 4 = t.val.testBit 3 ∧
        (2*t.val).testBit 5 = t.val.testBit 4 ∧
        (2*t.val).testBit 6 = t.val.testBit 5 ∧
        (2*t.val).testBit 7 = t.val.testBit 6 := by decide
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := he ⟨i,hi⟩
    simp only [ops,SizeEight.ops,interior,flip,SizeEight.flip,sign,SizeEight.sign,h1,h2,h3,h4,h5,h6,h7,mul_zero]
  same := by
    intro y
    simp only [ops,col,mirror,first_digit]
  corner := by
    apply inverse_corner _ _ (interior_laws q) (by rfl) _ extract
    intro x g
    have hz : (head 0 : R q) = 0 := by rfl
    simp only [ops,col,mul,interior,hz,first_digit,zero_mul,zero_add,add_zero]
  column := by
    intro y
    obtain ⟨r1,t1,c1,r2,t2,c2,r3,t3,c3,r4,t4,c4,r5,t5,c5,r6,t6,c6,r7,t7,c7⟩ := ends (inv y) y (cancel_value (model q) y)
    rw [← inverse_core]
    simp only [point,ops,SizeEight.ops,coordsNine,interior,col,SizeEight.col,tail_digit,short_head,short_drop,short_push,
      SizeEight.mul,zero_add]
    rw [c1,c2,c3,c4,c5,c6,c7]
  row := by
    intro y
    obtain ⟨r1,t1,c1,r2,t2,c2,r3,t3,c3,r4,t4,c4,r5,t5,c5,r6,t6,c6,r7,t7,c7⟩ := ends (inv y) y (cancel_value (model q) y)
    change (ops q).col ((ops q).mirror ((ops q).inv ((ops q).inv y))) / (q+1) = _
    rw [(model q).inv_twice]
    simp only [point,ops,SizeEight.ops,coordsNine,interior,col,SizeEight.col,mirror,tail_digit,short_head,short_drop,short_push,
      SizeEight.mul,zero_add]
    rw [t7,t6,t5,t4,t3,t2,t1]
  balance := by
    intro y
    have hs : 254 < signs 7 := by decide
    by_cases h : prefer (SizeEight.ops q) (coordsNine q) (point (ops q) y).v = true
    · refine ⟨0,by decide,?_,?_⟩ <;> rw [no_flip]
      exact h
    refine ⟨254,hs,?_,?_⟩
    · simp only [ops,interior,flip,sign,show (254 : ℕ).testBit 1 = true from rfl,
      show (254 : ℕ).testBit 2 = true from rfl,
      show (254 : ℕ).testBit 3 = true from rfl,
      show (254 : ℕ).testBit 4 = true from rfl,
      show (254 : ℕ).testBit 5 = true from rfl,
      show (254 : ℕ).testBit 6 = true from rfl,
      show (254 : ℕ).testBit 7 = true from rfl,
        ite_true,neg_one_mul,mul_neg_one,neg_neg]
    simp only [prefer,decide_eq_true_eq,← opposite_column] at h ⊢
    rw [Relay.Cluster.flip_twice (model q) hs]
    omega
  positive := by
    intro y
    by_cases h : (point (ops q) y).a ≤ (q+1)/2
    · refine ⟨0,by decide,?_,?_,?_⟩ <;> rw [no_flip]
      exact h
    refine ⟨1,by decide,?_,?_,?_⟩ <;>
      simp only [point,ops,col,tail_digit,first_digit,interior,flip,sign,show (1 : ℕ).testBit 0 = true from rfl,
      show (1 : ℕ).testBit 1 = false from rfl,
      show (1 : ℕ).testBit 2 = false from rfl,
      show (1 : ℕ).testBit 3 = false from rfl,
      show (1 : ℕ).testBit 4 = false from rfl,
      show (1 : ℕ).testBit 5 = false from rfl,
      show (1 : ℕ).testBit 6 = false from rfl,
      show (1 : ℕ).testBit 7 = false from rfl,
        ite_true,Bool.false_eq_true,ite_false,neg_one_mul,one_mul,mul_one] at h ⊢
    rw [Fin.val_neg]
    split <;> omega

end UnitriangularModularDiameter.Exact.Frames.SizeNine
