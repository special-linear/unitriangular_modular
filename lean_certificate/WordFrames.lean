module

public import FrameWord

/-! # Fast coordinates, diagonal signs and triangular substitution -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

/-- Negate a canonical residue without a division. -/
@[inline] def opposite {m : Nat} (x : Fin m) : Fin m :=
  if h : x.val = 0 then x else ⟨m-x.val, by omega⟩

@[inline] def signed {m : Nat} (s t : Bool) (x : Fin m) :=
  if s == t then x else opposite x

@[inline] def backSub0 {q : Nat} (h : q ≤ 4) (x : Fin (q+1)) :=
  opposite (residue h (dot0 x 0))

@[inline] def backSub1 {q : Nat} (h : q ≤ 4) (x a1 b1 : Fin (q+1)) :=
  opposite (residue h (dot1 x 0 a1 b1))

@[inline] def backSub2 {q : Nat} (h : q ≤ 4) (x a1 b1 a2 b2 : Fin (q+1)) :=
  opposite (residue h (dot2 x 0 a1 b1 a2 b2))

@[inline] def backSub3 {q : Nat} (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 : Fin (q+1)) :=
  opposite (residue h (dot3 x 0 a1 b1 a2 b2 a3 b3))

@[inline] def backSub4 {q : Nat} (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 : Fin (q+1)) :=
  opposite (residue h (dot4 x 0 a1 b1 a2 b2 a3 b3 a4 b4))

@[inline] def backSub5 {q : Nat} (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Fin (q+1)) :=
  opposite (residue h (dot5 x 0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5))

@[inline] def backSub6 {q : Nat} (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Fin (q+1)) :=
  opposite (residue h (dot6 x 0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6))

@[inline] def backSub7 {q : Nat} (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : Fin (q+1)) :=
  opposite (residue h (dot7 x 0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7))

namespace SizeSeven

variable {q : Nat}

@[inline] def rowCode (b : E q) :=
  ((UInt64.ofNat b.a01.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a02.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a03.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a04.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a05.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))).toNat

@[inline] def blockCode (b : E q) :=
  ((UInt64.ofNat b.a12.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a13.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a23.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a14.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a24.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a34.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a15.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a25.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a35.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a45.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))))))).toNat

@[inline] def columnCode (b : E q) :=
  ((UInt64.ofNat b.a06.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a16.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a26.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a36.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a46.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a56.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))).toNat

@[inline] def wordInverse (h : q ≤ 4) (b : E q) : E q :=
  let c01 := backSub0 h b.a01
  let c12 := backSub0 h b.a12
  let c02 := backSub1 h b.a02 b.a01 c12
  let c23 := backSub0 h b.a23
  let c13 := backSub1 h b.a13 b.a12 c23
  let c03 := backSub2 h b.a03 b.a01 c13 b.a02 c23
  let c34 := backSub0 h b.a34
  let c24 := backSub1 h b.a24 b.a23 c34
  let c14 := backSub2 h b.a14 b.a12 c24 b.a13 c34
  let c04 := backSub3 h b.a04 b.a01 c14 b.a02 c24 b.a03 c34
  let c45 := backSub0 h b.a45
  let c35 := backSub1 h b.a35 b.a34 c45
  let c25 := backSub2 h b.a25 b.a23 c35 b.a24 c45
  let c15 := backSub3 h b.a15 b.a12 c25 b.a13 c35 b.a14 c45
  let c05 := backSub4 h b.a05 b.a01 c15 b.a02 c25 b.a03 c35 b.a04 c45
  let c56 := backSub0 h b.a56
  let c46 := backSub1 h b.a46 b.a45 c56
  let c36 := backSub2 h b.a36 b.a34 c46 b.a35 c56
  let c26 := backSub3 h b.a26 b.a23 c36 b.a24 c46 b.a25 c56
  let c16 := backSub4 h b.a16 b.a12 c26 b.a13 c36 b.a14 c46 b.a15 c56
  let c06 := backSub5 h b.a06 b.a01 c16 b.a02 c26 b.a03 c36 b.a04 c46 b.a05 c56
  ⟨c01,c02,c12,c03,c13,c23,c04,c14,c24,c34,c05,c15,c25,c35,c45,c06,c16,c26,c36,c46,c56⟩

@[inline] def wordSign (s : Nat) (b : E q) : E q :=
  ⟨signed (s.testBit 0) (s.testBit 1) b.a01,
   signed (s.testBit 0) (s.testBit 2) b.a02,
   signed (s.testBit 1) (s.testBit 2) b.a12,
   signed (s.testBit 0) (s.testBit 3) b.a03,
   signed (s.testBit 1) (s.testBit 3) b.a13,
   signed (s.testBit 2) (s.testBit 3) b.a23,
   signed (s.testBit 0) (s.testBit 4) b.a04,
   signed (s.testBit 1) (s.testBit 4) b.a14,
   signed (s.testBit 2) (s.testBit 4) b.a24,
   signed (s.testBit 3) (s.testBit 4) b.a34,
   signed (s.testBit 0) (s.testBit 5) b.a05,
   signed (s.testBit 1) (s.testBit 5) b.a15,
   signed (s.testBit 2) (s.testBit 5) b.a25,
   signed (s.testBit 3) (s.testBit 5) b.a35,
   signed (s.testBit 4) (s.testBit 5) b.a45,
   signed (s.testBit 0) false b.a06,
   signed (s.testBit 1) false b.a16,
   signed (s.testBit 2) false b.a26,
   signed (s.testBit 3) false b.a36,
   signed (s.testBit 4) false b.a46,
   signed (s.testBit 5) false b.a56⟩

def quinaryOps : Ops 5 4 (E 4) :=
  {ops 4 with
    col := fun b => columnCode b
    row := fun b => rowCode b
    block := fun b => blockCode b
    inv := fun b => wordInverse (by decide) b
    flip := fun s b => wordSign s b
    mul := quinaryProducts.mul}

end SizeSeven

namespace SizeEight

variable {q : Nat}

@[inline] def rowCode (b : E q) :=
  ((UInt64.ofNat b.a01.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a02.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a03.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a04.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a05.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a06.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))).toNat

@[inline] def blockCode (b : E q) :=
  ((UInt64.ofNat b.a12.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a13.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a23.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a14.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a24.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a34.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a15.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a25.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a35.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a45.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a16.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a26.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a36.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a46.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a56.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))))))))))).toNat

@[inline] def columnCode (b : E q) :=
  ((UInt64.ofNat b.a07.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a17.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a27.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a37.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a47.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a57.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a67.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))).toNat

@[inline] def wordInverse (h : q ≤ 4) (b : E q) : E q :=
  let c01 := backSub0 h b.a01
  let c12 := backSub0 h b.a12
  let c02 := backSub1 h b.a02 b.a01 c12
  let c23 := backSub0 h b.a23
  let c13 := backSub1 h b.a13 b.a12 c23
  let c03 := backSub2 h b.a03 b.a01 c13 b.a02 c23
  let c34 := backSub0 h b.a34
  let c24 := backSub1 h b.a24 b.a23 c34
  let c14 := backSub2 h b.a14 b.a12 c24 b.a13 c34
  let c04 := backSub3 h b.a04 b.a01 c14 b.a02 c24 b.a03 c34
  let c45 := backSub0 h b.a45
  let c35 := backSub1 h b.a35 b.a34 c45
  let c25 := backSub2 h b.a25 b.a23 c35 b.a24 c45
  let c15 := backSub3 h b.a15 b.a12 c25 b.a13 c35 b.a14 c45
  let c05 := backSub4 h b.a05 b.a01 c15 b.a02 c25 b.a03 c35 b.a04 c45
  let c56 := backSub0 h b.a56
  let c46 := backSub1 h b.a46 b.a45 c56
  let c36 := backSub2 h b.a36 b.a34 c46 b.a35 c56
  let c26 := backSub3 h b.a26 b.a23 c36 b.a24 c46 b.a25 c56
  let c16 := backSub4 h b.a16 b.a12 c26 b.a13 c36 b.a14 c46 b.a15 c56
  let c06 := backSub5 h b.a06 b.a01 c16 b.a02 c26 b.a03 c36 b.a04 c46 b.a05 c56
  let c67 := backSub0 h b.a67
  let c57 := backSub1 h b.a57 b.a56 c67
  let c47 := backSub2 h b.a47 b.a45 c57 b.a46 c67
  let c37 := backSub3 h b.a37 b.a34 c47 b.a35 c57 b.a36 c67
  let c27 := backSub4 h b.a27 b.a23 c37 b.a24 c47 b.a25 c57 b.a26 c67
  let c17 := backSub5 h b.a17 b.a12 c27 b.a13 c37 b.a14 c47 b.a15 c57 b.a16 c67
  let c07 := backSub6 h b.a07 b.a01 c17 b.a02 c27 b.a03 c37 b.a04 c47 b.a05 c57 b.a06 c67
  ⟨c01,c02,c12,c03,c13,c23,c04,c14,c24,c34,c05,c15,c25,c35,c45,c06,c16,c26,c36,c46,c56,c07,c17,c27,c37,c47,c57,c67⟩

@[inline] def wordSign (s : Nat) (b : E q) : E q :=
  ⟨signed (s.testBit 0) (s.testBit 1) b.a01,
   signed (s.testBit 0) (s.testBit 2) b.a02,
   signed (s.testBit 1) (s.testBit 2) b.a12,
   signed (s.testBit 0) (s.testBit 3) b.a03,
   signed (s.testBit 1) (s.testBit 3) b.a13,
   signed (s.testBit 2) (s.testBit 3) b.a23,
   signed (s.testBit 0) (s.testBit 4) b.a04,
   signed (s.testBit 1) (s.testBit 4) b.a14,
   signed (s.testBit 2) (s.testBit 4) b.a24,
   signed (s.testBit 3) (s.testBit 4) b.a34,
   signed (s.testBit 0) (s.testBit 5) b.a05,
   signed (s.testBit 1) (s.testBit 5) b.a15,
   signed (s.testBit 2) (s.testBit 5) b.a25,
   signed (s.testBit 3) (s.testBit 5) b.a35,
   signed (s.testBit 4) (s.testBit 5) b.a45,
   signed (s.testBit 0) (s.testBit 6) b.a06,
   signed (s.testBit 1) (s.testBit 6) b.a16,
   signed (s.testBit 2) (s.testBit 6) b.a26,
   signed (s.testBit 3) (s.testBit 6) b.a36,
   signed (s.testBit 4) (s.testBit 6) b.a46,
   signed (s.testBit 5) (s.testBit 6) b.a56,
   signed (s.testBit 0) false b.a07,
   signed (s.testBit 1) false b.a17,
   signed (s.testBit 2) false b.a27,
   signed (s.testBit 3) false b.a37,
   signed (s.testBit 4) false b.a47,
   signed (s.testBit 5) false b.a57,
   signed (s.testBit 6) false b.a67⟩

def ternaryOps : Ops 6 2 (E 2) :=
  {ops 2 with
    col := fun b => columnCode b
    row := fun b => rowCode b
    block := fun b => blockCode b
    inv := fun b => wordInverse (by decide) b
    flip := fun s b => wordSign s b
    mul := ternaryProducts.mul}

def quinaryOps : Ops 6 4 (E 4) :=
  {ops 4 with
    col := fun b => columnCode b
    row := fun b => rowCode b
    block := fun b => blockCode b
    inv := fun b => wordInverse (by decide) b
    flip := fun s b => wordSign s b
    mul := quinaryProducts.mul}

end SizeEight

namespace SizeNine

variable {q : Nat}

@[inline] def rowCode (b : E q) :=
  ((UInt64.ofNat b.a01.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a02.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a03.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a04.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a05.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a06.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a07.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))).toNat

@[inline] def blockCode (b : E q) :=
  ((UInt64.ofNat b.a12.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a13.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a23.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a14.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a24.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a34.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a15.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a25.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a35.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a45.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a16.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a26.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a36.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a46.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a56.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a17.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a27.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a37.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a47.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a57.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a67.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))))))))))))))))).toNat

@[inline] def columnCode (b : E q) :=
  ((UInt64.ofNat b.a08.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a18.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a28.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a38.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a48.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a58.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a68.val + UInt64.ofNat (q+1) *
    (UInt64.ofNat b.a78.val + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))))).toNat

@[inline] def wordInverse (h : q ≤ 4) (b : E q) : E q :=
  let c01 := backSub0 h b.a01
  let c12 := backSub0 h b.a12
  let c02 := backSub1 h b.a02 b.a01 c12
  let c23 := backSub0 h b.a23
  let c13 := backSub1 h b.a13 b.a12 c23
  let c03 := backSub2 h b.a03 b.a01 c13 b.a02 c23
  let c34 := backSub0 h b.a34
  let c24 := backSub1 h b.a24 b.a23 c34
  let c14 := backSub2 h b.a14 b.a12 c24 b.a13 c34
  let c04 := backSub3 h b.a04 b.a01 c14 b.a02 c24 b.a03 c34
  let c45 := backSub0 h b.a45
  let c35 := backSub1 h b.a35 b.a34 c45
  let c25 := backSub2 h b.a25 b.a23 c35 b.a24 c45
  let c15 := backSub3 h b.a15 b.a12 c25 b.a13 c35 b.a14 c45
  let c05 := backSub4 h b.a05 b.a01 c15 b.a02 c25 b.a03 c35 b.a04 c45
  let c56 := backSub0 h b.a56
  let c46 := backSub1 h b.a46 b.a45 c56
  let c36 := backSub2 h b.a36 b.a34 c46 b.a35 c56
  let c26 := backSub3 h b.a26 b.a23 c36 b.a24 c46 b.a25 c56
  let c16 := backSub4 h b.a16 b.a12 c26 b.a13 c36 b.a14 c46 b.a15 c56
  let c06 := backSub5 h b.a06 b.a01 c16 b.a02 c26 b.a03 c36 b.a04 c46 b.a05 c56
  let c67 := backSub0 h b.a67
  let c57 := backSub1 h b.a57 b.a56 c67
  let c47 := backSub2 h b.a47 b.a45 c57 b.a46 c67
  let c37 := backSub3 h b.a37 b.a34 c47 b.a35 c57 b.a36 c67
  let c27 := backSub4 h b.a27 b.a23 c37 b.a24 c47 b.a25 c57 b.a26 c67
  let c17 := backSub5 h b.a17 b.a12 c27 b.a13 c37 b.a14 c47 b.a15 c57 b.a16 c67
  let c07 := backSub6 h b.a07 b.a01 c17 b.a02 c27 b.a03 c37 b.a04 c47 b.a05 c57 b.a06 c67
  let c78 := backSub0 h b.a78
  let c68 := backSub1 h b.a68 b.a67 c78
  let c58 := backSub2 h b.a58 b.a56 c68 b.a57 c78
  let c48 := backSub3 h b.a48 b.a45 c58 b.a46 c68 b.a47 c78
  let c38 := backSub4 h b.a38 b.a34 c48 b.a35 c58 b.a36 c68 b.a37 c78
  let c28 := backSub5 h b.a28 b.a23 c38 b.a24 c48 b.a25 c58 b.a26 c68 b.a27 c78
  let c18 := backSub6 h b.a18 b.a12 c28 b.a13 c38 b.a14 c48 b.a15 c58 b.a16 c68 b.a17 c78
  let c08 := backSub7 h b.a08 b.a01 c18 b.a02 c28 b.a03 c38 b.a04 c48 b.a05 c58 b.a06 c68 b.a07 c78
  ⟨c01,c02,c12,c03,c13,c23,c04,c14,c24,c34,c05,c15,c25,c35,c45,c06,c16,c26,c36,c46,c56,c07,c17,c27,c37,c47,c57,c67,c08,c18,c28,c38,c48,c58,c68,c78⟩

@[inline] def wordSign (s : Nat) (b : E q) : E q :=
  ⟨signed (s.testBit 0) (s.testBit 1) b.a01,
   signed (s.testBit 0) (s.testBit 2) b.a02,
   signed (s.testBit 1) (s.testBit 2) b.a12,
   signed (s.testBit 0) (s.testBit 3) b.a03,
   signed (s.testBit 1) (s.testBit 3) b.a13,
   signed (s.testBit 2) (s.testBit 3) b.a23,
   signed (s.testBit 0) (s.testBit 4) b.a04,
   signed (s.testBit 1) (s.testBit 4) b.a14,
   signed (s.testBit 2) (s.testBit 4) b.a24,
   signed (s.testBit 3) (s.testBit 4) b.a34,
   signed (s.testBit 0) (s.testBit 5) b.a05,
   signed (s.testBit 1) (s.testBit 5) b.a15,
   signed (s.testBit 2) (s.testBit 5) b.a25,
   signed (s.testBit 3) (s.testBit 5) b.a35,
   signed (s.testBit 4) (s.testBit 5) b.a45,
   signed (s.testBit 0) (s.testBit 6) b.a06,
   signed (s.testBit 1) (s.testBit 6) b.a16,
   signed (s.testBit 2) (s.testBit 6) b.a26,
   signed (s.testBit 3) (s.testBit 6) b.a36,
   signed (s.testBit 4) (s.testBit 6) b.a46,
   signed (s.testBit 5) (s.testBit 6) b.a56,
   signed (s.testBit 0) (s.testBit 7) b.a07,
   signed (s.testBit 1) (s.testBit 7) b.a17,
   signed (s.testBit 2) (s.testBit 7) b.a27,
   signed (s.testBit 3) (s.testBit 7) b.a37,
   signed (s.testBit 4) (s.testBit 7) b.a47,
   signed (s.testBit 5) (s.testBit 7) b.a57,
   signed (s.testBit 6) (s.testBit 7) b.a67,
   signed (s.testBit 0) false b.a08,
   signed (s.testBit 1) false b.a18,
   signed (s.testBit 2) false b.a28,
   signed (s.testBit 3) false b.a38,
   signed (s.testBit 4) false b.a48,
   signed (s.testBit 5) false b.a58,
   signed (s.testBit 6) false b.a68,
   signed (s.testBit 7) false b.a78⟩

def ternaryOps : Ops 7 2 (E 2) :=
  {ops 2 with
    col := fun b => columnCode b
    row := fun b => rowCode b
    block := fun b => blockCode b
    inv := fun b => wordInverse (by decide) b
    flip := fun s b => wordSign s b
    mul := ternaryProducts.mul}

end SizeNine

end UnitriangularModularDiameter.Exact.Frames
