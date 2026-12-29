module

public import ExactDiameters.Joint.JointCore
public import ExactDiameters.Frames.Transfer.InsideEight
public import ExactDiameters.Frames.Reduction.FrameSigns
import Mathlib.Tactic.Ring

/-! # Boundary vectors and the middle block in size 8 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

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
    SizeSeven.head (q := q) (pushDigit x y) = x := head_push x y

private theorem short_drop (x : R q) (y : ℕ) :
    SizeSeven.dropDigit q (pushDigit x y) = y := drop_push x y

private theorem short_push (x : R q) (y : ℕ) :
    SizeSeven.pushDigit x y = pushDigit x y := rfl

/-- The non-corner entries of the first row and final column in the
identity product give the two vector actions. -/
private theorem ends (u y : E q) (hu : mul u y = zero) :
    -u.a01 = y.a01 ∧
    -u.a01 = y.a01 ∧
    -y.a17 + u.a12 * (-y.a27) + u.a13 * (-y.a37) + u.a14 * (-y.a47) + u.a15 * (-y.a57) + u.a16 * (-y.a67) = u.a17 ∧
    -u.a02 + (-u.a01) * y.a12 = y.a02 ∧
    -u.a02 + y.a12 * (-u.a01) = y.a02 ∧
    -y.a27 + u.a23 * (-y.a37) + u.a24 * (-y.a47) + u.a25 * (-y.a57) + u.a26 * (-y.a67) = u.a27 ∧
    -u.a03 + (-u.a01) * y.a13 + (-u.a02) * y.a23 = y.a03 ∧
    -u.a03 + y.a23 * (-u.a02) + y.a13 * (-u.a01) = y.a03 ∧
    -y.a37 + u.a34 * (-y.a47) + u.a35 * (-y.a57) + u.a36 * (-y.a67) = u.a37 ∧
    -u.a04 + (-u.a01) * y.a14 + (-u.a02) * y.a24 + (-u.a03) * y.a34 = y.a04 ∧
    -u.a04 + y.a34 * (-u.a03) + y.a24 * (-u.a02) + y.a14 * (-u.a01) = y.a04 ∧
    -y.a47 + u.a45 * (-y.a57) + u.a46 * (-y.a67) = u.a47 ∧
    -u.a05 + (-u.a01) * y.a15 + (-u.a02) * y.a25 + (-u.a03) * y.a35 + (-u.a04) * y.a45 = y.a05 ∧
    -u.a05 + y.a45 * (-u.a04) + y.a35 * (-u.a03) + y.a25 * (-u.a02) + y.a15 * (-u.a01) = y.a05 ∧
    -y.a57 + u.a56 * (-y.a67) = u.a57 ∧
    -u.a06 + (-u.a01) * y.a16 + (-u.a02) * y.a26 + (-u.a03) * y.a36 + (-u.a04) * y.a46 + (-u.a05) * y.a56 = y.a06 ∧
    -u.a06 + y.a56 * (-u.a05) + y.a46 * (-u.a04) + y.a36 * (-u.a03) + y.a26 * (-u.a02) + y.a16 * (-u.a01) = y.a06 ∧
    -y.a67 = u.a67 := by
  have r1 : u.a01 + y.a01 = 0 := congrArg E.a01 hu
  have c1 : u.a17 + y.a17 + u.a12 * y.a27 + u.a13 * y.a37 + u.a14 * y.a47 + u.a15 * y.a57 + u.a16 * y.a67 = 0 := congrArg E.a17 hu
  have r2 : u.a02 + y.a02 + u.a01 * y.a12 = 0 := congrArg E.a02 hu
  have c2 : u.a27 + y.a27 + u.a23 * y.a37 + u.a24 * y.a47 + u.a25 * y.a57 + u.a26 * y.a67 = 0 := congrArg E.a27 hu
  have r3 : u.a03 + y.a03 + u.a01 * y.a13 + u.a02 * y.a23 = 0 := congrArg E.a03 hu
  have c3 : u.a37 + y.a37 + u.a34 * y.a47 + u.a35 * y.a57 + u.a36 * y.a67 = 0 := congrArg E.a37 hu
  have r4 : u.a04 + y.a04 + u.a01 * y.a14 + u.a02 * y.a24 + u.a03 * y.a34 = 0 := congrArg E.a04 hu
  have c4 : u.a47 + y.a47 + u.a45 * y.a57 + u.a46 * y.a67 = 0 := congrArg E.a47 hu
  have r5 : u.a05 + y.a05 + u.a01 * y.a15 + u.a02 * y.a25 + u.a03 * y.a35 + u.a04 * y.a45 = 0 := congrArg E.a05 hu
  have c5 : u.a57 + y.a57 + u.a56 * y.a67 = 0 := congrArg E.a57 hu
  have r6 : u.a06 + y.a06 + u.a01 * y.a16 + u.a02 * y.a26 + u.a03 * y.a36 + u.a04 * y.a46 + u.a05 * y.a56 = 0 := congrArg E.a06 hu
  have c6 : u.a67 + y.a67 = 0 := congrArg E.a67 hu
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      -u.a01 = y.a01 - (u.a01 + y.a01) := by ring
      _ = y.a01 := by rw [r1,sub_zero]
  · calc
      -u.a01 = y.a01 - (u.a01 + y.a01) := by ring
      _ = y.a01 := by rw [r1,sub_zero]
  · calc
      -y.a17 + u.a12 * (-y.a27) + u.a13 * (-y.a37) + u.a14 * (-y.a47) + u.a15 * (-y.a57) + u.a16 * (-y.a67) = u.a17 - (u.a17 + y.a17 + u.a12 * y.a27 + u.a13 * y.a37 + u.a14 * y.a47 + u.a15 * y.a57 + u.a16 * y.a67) := by ring
      _ = u.a17 := by rw [c1,sub_zero]
  · calc
      -u.a02 + (-u.a01) * y.a12 = y.a02 - (u.a02 + y.a02 + u.a01 * y.a12) := by ring
      _ = y.a02 := by rw [r2,sub_zero]
  · calc
      -u.a02 + y.a12 * (-u.a01) = y.a02 - (u.a02 + y.a02 + u.a01 * y.a12) := by ring
      _ = y.a02 := by rw [r2,sub_zero]
  · calc
      -y.a27 + u.a23 * (-y.a37) + u.a24 * (-y.a47) + u.a25 * (-y.a57) + u.a26 * (-y.a67) = u.a27 - (u.a27 + y.a27 + u.a23 * y.a37 + u.a24 * y.a47 + u.a25 * y.a57 + u.a26 * y.a67) := by ring
      _ = u.a27 := by rw [c2,sub_zero]
  · calc
      -u.a03 + (-u.a01) * y.a13 + (-u.a02) * y.a23 = y.a03 - (u.a03 + y.a03 + u.a01 * y.a13 + u.a02 * y.a23) := by ring
      _ = y.a03 := by rw [r3,sub_zero]
  · calc
      -u.a03 + y.a23 * (-u.a02) + y.a13 * (-u.a01) = y.a03 - (u.a03 + y.a03 + u.a01 * y.a13 + u.a02 * y.a23) := by ring
      _ = y.a03 := by rw [r3,sub_zero]
  · calc
      -y.a37 + u.a34 * (-y.a47) + u.a35 * (-y.a57) + u.a36 * (-y.a67) = u.a37 - (u.a37 + y.a37 + u.a34 * y.a47 + u.a35 * y.a57 + u.a36 * y.a67) := by ring
      _ = u.a37 := by rw [c3,sub_zero]
  · calc
      -u.a04 + (-u.a01) * y.a14 + (-u.a02) * y.a24 + (-u.a03) * y.a34 = y.a04 - (u.a04 + y.a04 + u.a01 * y.a14 + u.a02 * y.a24 + u.a03 * y.a34) := by ring
      _ = y.a04 := by rw [r4,sub_zero]
  · calc
      -u.a04 + y.a34 * (-u.a03) + y.a24 * (-u.a02) + y.a14 * (-u.a01) = y.a04 - (u.a04 + y.a04 + u.a01 * y.a14 + u.a02 * y.a24 + u.a03 * y.a34) := by ring
      _ = y.a04 := by rw [r4,sub_zero]
  · calc
      -y.a47 + u.a45 * (-y.a57) + u.a46 * (-y.a67) = u.a47 - (u.a47 + y.a47 + u.a45 * y.a57 + u.a46 * y.a67) := by ring
      _ = u.a47 := by rw [c4,sub_zero]
  · calc
      -u.a05 + (-u.a01) * y.a15 + (-u.a02) * y.a25 + (-u.a03) * y.a35 + (-u.a04) * y.a45 = y.a05 - (u.a05 + y.a05 + u.a01 * y.a15 + u.a02 * y.a25 + u.a03 * y.a35 + u.a04 * y.a45) := by ring
      _ = y.a05 := by rw [r5,sub_zero]
  · calc
      -u.a05 + y.a45 * (-u.a04) + y.a35 * (-u.a03) + y.a25 * (-u.a02) + y.a15 * (-u.a01) = y.a05 - (u.a05 + y.a05 + u.a01 * y.a15 + u.a02 * y.a25 + u.a03 * y.a35 + u.a04 * y.a45) := by ring
      _ = y.a05 := by rw [r5,sub_zero]
  · calc
      -y.a57 + u.a56 * (-y.a67) = u.a57 - (u.a57 + y.a57 + u.a56 * y.a67) := by ring
      _ = u.a57 := by rw [c5,sub_zero]
  · calc
      -u.a06 + (-u.a01) * y.a16 + (-u.a02) * y.a26 + (-u.a03) * y.a36 + (-u.a04) * y.a46 + (-u.a05) * y.a56 = y.a06 - (u.a06 + y.a06 + u.a01 * y.a16 + u.a02 * y.a26 + u.a03 * y.a36 + u.a04 * y.a46 + u.a05 * y.a56) := by ring
      _ = y.a06 := by rw [r6,sub_zero]
  · calc
      -u.a06 + y.a56 * (-u.a05) + y.a46 * (-u.a04) + y.a36 * (-u.a03) + y.a26 * (-u.a02) + y.a16 * (-u.a01) = y.a06 - (u.a06 + y.a06 + u.a01 * y.a16 + u.a02 * y.a26 + u.a03 * y.a36 + u.a04 * y.a46 + u.a05 * y.a56) := by ring
      _ = y.a06 := by rw [r6,sub_zero]
  · calc
      -y.a67 = u.a67 - (u.a67 + y.a67) := by ring
      _ = u.a67 := by rw [c6,sub_zero]

private theorem extract (g : E q) :
    (ops q).mul ((coordsEight q).build (point (ops q) g))
      ((interior q).frame 0 ((interior q).core g)) = g := by
  obtain ⟨r1,t1,c1,r2,t2,c2,r3,t3,c3,r4,t4,c4,r5,t5,c5,r6,t6,c6⟩ := ends (inv g) g (cancel_value (model q) g)
  have hz : (head 0 : R q) = 0 := by rfl
  simp only [point,ops,coordsEight,interior,col,mirror,tail_digit,first_digit,
    head_val,head_push,drop_push,mul,hz,mul_zero,zero_mul,zero_add,add_zero]
  rw [r6,r5,r4,r3,r2,r1]

private theorem inverse_core (y : E q) :
    (interior q).core ((ops q).inv y) = (SizeSeven.ops q).inv ((interior q).core y) := by
  apply middle_inverse (SizeSeven.model q) (model q) (w := interior q) (by rfl)
  intro x g
  simp [interior,ops,SizeSeven.ops,mul,SizeSeven.mul]

private theorem no_flip (y : E q) : (ops q).flip 0 y = y := by
  simp only [ops,flip,sign,show (0 : ℕ).testBit 0 = false from rfl,
      show (0 : ℕ).testBit 1 = false from rfl,
      show (0 : ℕ).testBit 2 = false from rfl,
      show (0 : ℕ).testBit 3 = false from rfl,
      show (0 : ℕ).testBit 4 = false from rfl,
      show (0 : ℕ).testBit 5 = false from rfl,
      show (0 : ℕ).testBit 6 = false from rfl,
    Bool.false_eq_true,ite_false,one_mul,mul_one]

private theorem opposite_column (y : E q) :
    (point (ops q) ((ops q).flip 126 y)).v =
      (SizeSeven.ops q).col ((coordsEight q).negate (point (ops q) y).v) := by
  simp only [point,ops,SizeSeven.ops,coordsEight,col,SizeSeven.col,tail_digit,short_head,short_drop,short_push,
    flip,sign,show (126 : ℕ).testBit 1 = true from rfl,
      show (126 : ℕ).testBit 2 = true from rfl,
      show (126 : ℕ).testBit 3 = true from rfl,
      show (126 : ℕ).testBit 4 = true from rfl,
      show (126 : ℕ).testBit 5 = true from rfl,
      show (126 : ℕ).testBit 6 = true from rfl,
    ite_true,neg_one_mul]

theorem joint_laws (q : ℕ) : Laws (SizeSeven.ops q) (ops q) (interior q) (coordsEight q) where
  decompose := extract
  inverse := inverse_core
  reflect := by intro y; rfl
  signed := by
    intro i hi y
    have he : ∀ t : Fin 64,
        (2*t.val).testBit 1 = t.val.testBit 0 ∧
        (2*t.val).testBit 2 = t.val.testBit 1 ∧
        (2*t.val).testBit 3 = t.val.testBit 2 ∧
        (2*t.val).testBit 4 = t.val.testBit 3 ∧
        (2*t.val).testBit 5 = t.val.testBit 4 ∧
        (2*t.val).testBit 6 = t.val.testBit 5 := by decide
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := he ⟨i,hi⟩
    simp only [ops,SizeSeven.ops,interior,flip,SizeSeven.flip,sign,SizeSeven.sign,h1,h2,h3,h4,h5,h6,mul_zero]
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
    obtain ⟨r1,t1,c1,r2,t2,c2,r3,t3,c3,r4,t4,c4,r5,t5,c5,r6,t6,c6⟩ := ends (inv y) y (cancel_value (model q) y)
    rw [← inverse_core]
    simp only [point,ops,SizeSeven.ops,coordsEight,interior,col,SizeSeven.col,tail_digit,short_head,short_drop,short_push,
      SizeSeven.mul,zero_add]
    rw [c1,c2,c3,c4,c5,c6]
  row := by
    intro y
    obtain ⟨r1,t1,c1,r2,t2,c2,r3,t3,c3,r4,t4,c4,r5,t5,c5,r6,t6,c6⟩ := ends (inv y) y (cancel_value (model q) y)
    change (ops q).col ((ops q).mirror ((ops q).inv ((ops q).inv y))) / (q+1) = _
    rw [(model q).inv_twice]
    simp only [point,ops,SizeSeven.ops,coordsEight,interior,col,SizeSeven.col,mirror,tail_digit,short_head,short_drop,short_push,
      SizeSeven.mul,zero_add]
    rw [t6,t5,t4,t3,t2,t1]
  balance := by
    intro y
    have hs : 126 < signs 6 := by decide
    by_cases h : prefer (SizeSeven.ops q) (coordsEight q) (point (ops q) y).v = true
    · refine ⟨0,by decide,?_,?_⟩ <;> rw [no_flip]
      exact h
    refine ⟨126,hs,?_,?_⟩
    · simp only [ops,interior,flip,sign,show (126 : ℕ).testBit 1 = true from rfl,
      show (126 : ℕ).testBit 2 = true from rfl,
      show (126 : ℕ).testBit 3 = true from rfl,
      show (126 : ℕ).testBit 4 = true from rfl,
      show (126 : ℕ).testBit 5 = true from rfl,
      show (126 : ℕ).testBit 6 = true from rfl,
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
        ite_true,Bool.false_eq_true,ite_false,neg_one_mul,one_mul,mul_one] at h ⊢
    rw [Fin.val_neg]
    split <;> omega

end UnitriangularModularDiameter.Exact.Frames.SizeEight
