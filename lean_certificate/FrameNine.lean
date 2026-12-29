module

public import LiftFrames

/-! # Coordinate calculations for matrices of size 9 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

open Frames
abbrev R (q : Nat) := Fin (q+1)
abbrev Color := Fin 8

variable {q : Nat}

structure E (q : Nat) where
  a01 : R q
  a02 : R q
  a12 : R q
  a03 : R q
  a13 : R q
  a23 : R q
  a04 : R q
  a14 : R q
  a24 : R q
  a34 : R q
  a05 : R q
  a15 : R q
  a25 : R q
  a35 : R q
  a45 : R q
  a06 : R q
  a16 : R q
  a26 : R q
  a36 : R q
  a46 : R q
  a56 : R q
  a07 : R q
  a17 : R q
  a27 : R q
  a37 : R q
  a47 : R q
  a57 : R q
  a67 : R q
  a08 : R q
  a18 : R q
  a28 : R q
  a38 : R q
  a48 : R q
  a58 : R q
  a68 : R q
  a78 : R q
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

def zero : E q := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def pushDigit (x : R q) (y : Nat) := x.val + (q+1)*y

@[inline] def head (i : Nat) : R q := ⟨i % (q+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

@[inline] def dropDigit (q i : Nat) := i / (q+1)

@[inline] def row (b : E q) : Nat :=
  pushDigit b.a01 (pushDigit b.a02 (pushDigit b.a03 (pushDigit b.a04 (pushDigit b.a05 (pushDigit b.a06 (pushDigit b.a07 (0)))))))

@[inline] def block (b : E q) : Nat :=
  pushDigit b.a12 (pushDigit b.a13 (pushDigit b.a23 (pushDigit b.a14 (pushDigit b.a24 (pushDigit b.a34 (pushDigit b.a15 (pushDigit b.a25 (pushDigit b.a35 (pushDigit b.a45 (pushDigit b.a16 (pushDigit b.a26 (pushDigit b.a36 (pushDigit b.a46 (pushDigit b.a56 (pushDigit b.a17 (pushDigit b.a27 (pushDigit b.a37 (pushDigit b.a47 (pushDigit b.a57 (pushDigit b.a67 (0)))))))))))))))))))))

@[inline] def col (b : E q) : Nat :=
  pushDigit b.a08 (pushDigit b.a18 (pushDigit b.a28 (pushDigit b.a38 (pushDigit b.a48 (pushDigit b.a58 (pushDigit b.a68 (pushDigit b.a78 (0))))))))

@[inline] def top (b : E q) : Nat :=
  pushDigit b.a12 (pushDigit b.a13 (pushDigit b.a14 (pushDigit b.a15 (pushDigit b.a16 (pushDigit b.a17 (0))))))

@[inline] def join (q h r : Nat) : E q :=
  {zero with
    a01 := head (q := q) (r)
    a02 := head (q := q) (dropDigit q (r))
    a03 := head (q := q) (dropDigit q (dropDigit q (r)))
    a04 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (r))))
    a05 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (r)))))
    a06 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (r))))))
    a07 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (r)))))))
    a12 := head (q := q) (h)
    a13 := head (q := q) (dropDigit q (h))
    a23 := head (q := q) (dropDigit q (dropDigit q (h)))
    a14 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (h))))
    a24 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))
    a34 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))
    a15 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))
    a25 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))))
    a35 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))))
    a45 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))))))
    a16 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))))))
    a26 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))))))))
    a36 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))))))))
    a46 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))))))))))
    a56 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))))))))))
    a17 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))))))))))))
    a27 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))))))))))))
    a37 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))))))))))))))
    a47 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))))))))))))))
    a57 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))))))))))))))))
    a67 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))))))))))))))))))}

def column (q v : Nat) : E q :=
  {zero with
    a08 := head (q := q) (v)
    a18 := head (q := q) (dropDigit q (v))
    a28 := head (q := q) (dropDigit q (dropDigit q (v)))
    a38 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (v))))
    a48 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (v)))))
    a58 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (v))))))
    a68 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (v)))))))
    a78 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (v))))))))}

def first (q v : Nat) : E q :=
  {zero with
    a12 := head (q := q) (v)
    a13 := head (q := q) (dropDigit q (v))
    a14 := head (q := q) (dropDigit q (dropDigit q (v)))
    a15 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (v))))
    a16 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (v)))))
    a17 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (v))))))}

def withRow (b : E q) (r : Nat) : E q :=
  {b with
    a01 := head (q := q) (r)
    a02 := head (q := q) (dropDigit q (r))
    a03 := head (q := q) (dropDigit q (dropDigit q (r)))
    a04 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (r))))
    a05 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (r)))))
    a06 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (r))))))
    a07 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (r)))))))}

def withCorner (b p : E q) : E q := {b with a08 := p.a08}

def read (q v : Nat) : E q :=
  ⟨head (v / (q+1)^0),
   head (v / (q+1)^1),
   head (v / (q+1)^2),
   head (v / (q+1)^3),
   head (v / (q+1)^4),
   head (v / (q+1)^5),
   head (v / (q+1)^6),
   head (v / (q+1)^7),
   head (v / (q+1)^8),
   head (v / (q+1)^9),
   head (v / (q+1)^10),
   head (v / (q+1)^11),
   head (v / (q+1)^12),
   head (v / (q+1)^13),
   head (v / (q+1)^14),
   head (v / (q+1)^15),
   head (v / (q+1)^16),
   head (v / (q+1)^17),
   head (v / (q+1)^18),
   head (v / (q+1)^19),
   head (v / (q+1)^20),
   head (v / (q+1)^21),
   head (v / (q+1)^22),
   head (v / (q+1)^23),
   head (v / (q+1)^24),
   head (v / (q+1)^25),
   head (v / (q+1)^26),
   head (v / (q+1)^27),
   head (v / (q+1)^28),
   head (v / (q+1)^29),
   head (v / (q+1)^30),
   head (v / (q+1)^31),
   head (v / (q+1)^32),
   head (v / (q+1)^33),
   head (v / (q+1)^34),
   head (v / (q+1)^35)⟩

def normal (q v : Nat) : Nat :=
  let b := column q v
  let f (x : R q) := if x.val ≤ (q+1)/2 then x else -x
  col {b with
    a08 := f b.a08,
    a18 := f b.a18,
    a28 := f b.a28,
    a38 := f b.a38,
    a48 := f b.a48,
    a58 := f b.a58,
    a68 := f b.a68,
    a78 := f b.a78}

def mul (b c : E q) : E q :=
  ⟨b.a01 + c.a01,
   b.a02 + c.a02 + b.a01 * c.a12,
   b.a12 + c.a12,
   b.a03 + c.a03 + b.a01 * c.a13 + b.a02 * c.a23,
   b.a13 + c.a13 + b.a12 * c.a23,
   b.a23 + c.a23,
   b.a04 + c.a04 + b.a01 * c.a14 + b.a02 * c.a24 + b.a03 * c.a34,
   b.a14 + c.a14 + b.a12 * c.a24 + b.a13 * c.a34,
   b.a24 + c.a24 + b.a23 * c.a34,
   b.a34 + c.a34,
   b.a05 + c.a05 + b.a01 * c.a15 + b.a02 * c.a25 + b.a03 * c.a35 + b.a04 * c.a45,
   b.a15 + c.a15 + b.a12 * c.a25 + b.a13 * c.a35 + b.a14 * c.a45,
   b.a25 + c.a25 + b.a23 * c.a35 + b.a24 * c.a45,
   b.a35 + c.a35 + b.a34 * c.a45,
   b.a45 + c.a45,
   b.a06 + c.a06 + b.a01 * c.a16 + b.a02 * c.a26 + b.a03 * c.a36 + b.a04 * c.a46 + b.a05 * c.a56,
   b.a16 + c.a16 + b.a12 * c.a26 + b.a13 * c.a36 + b.a14 * c.a46 + b.a15 * c.a56,
   b.a26 + c.a26 + b.a23 * c.a36 + b.a24 * c.a46 + b.a25 * c.a56,
   b.a36 + c.a36 + b.a34 * c.a46 + b.a35 * c.a56,
   b.a46 + c.a46 + b.a45 * c.a56,
   b.a56 + c.a56,
   b.a07 + c.a07 + b.a01 * c.a17 + b.a02 * c.a27 + b.a03 * c.a37 + b.a04 * c.a47 + b.a05 * c.a57 + b.a06 * c.a67,
   b.a17 + c.a17 + b.a12 * c.a27 + b.a13 * c.a37 + b.a14 * c.a47 + b.a15 * c.a57 + b.a16 * c.a67,
   b.a27 + c.a27 + b.a23 * c.a37 + b.a24 * c.a47 + b.a25 * c.a57 + b.a26 * c.a67,
   b.a37 + c.a37 + b.a34 * c.a47 + b.a35 * c.a57 + b.a36 * c.a67,
   b.a47 + c.a47 + b.a45 * c.a57 + b.a46 * c.a67,
   b.a57 + c.a57 + b.a56 * c.a67,
   b.a67 + c.a67,
   b.a08 + c.a08 + b.a01 * c.a18 + b.a02 * c.a28 + b.a03 * c.a38 + b.a04 * c.a48 + b.a05 * c.a58 + b.a06 * c.a68 + b.a07 * c.a78,
   b.a18 + c.a18 + b.a12 * c.a28 + b.a13 * c.a38 + b.a14 * c.a48 + b.a15 * c.a58 + b.a16 * c.a68 + b.a17 * c.a78,
   b.a28 + c.a28 + b.a23 * c.a38 + b.a24 * c.a48 + b.a25 * c.a58 + b.a26 * c.a68 + b.a27 * c.a78,
   b.a38 + c.a38 + b.a34 * c.a48 + b.a35 * c.a58 + b.a36 * c.a68 + b.a37 * c.a78,
   b.a48 + c.a48 + b.a45 * c.a58 + b.a46 * c.a68 + b.a47 * c.a78,
   b.a58 + c.a58 + b.a56 * c.a68 + b.a57 * c.a78,
   b.a68 + c.a68 + b.a67 * c.a78,
   b.a78 + c.a78⟩

def mirror (b : E q) : E q :=
  ⟨b.a78, b.a68, b.a67, b.a58, b.a57, b.a56, b.a48, b.a47, b.a46, b.a45, b.a38, b.a37, b.a36, b.a35, b.a34, b.a28, b.a27, b.a26, b.a25, b.a24, b.a23, b.a18, b.a17, b.a16, b.a15, b.a14, b.a13, b.a12, b.a08, b.a07, b.a06, b.a05, b.a04, b.a03, b.a02, b.a01⟩

def inv (b : E q) : E q :=
  let c01 := -b.a01
  let c12 := -b.a12
  let c02 := -b.a02 - b.a01 * c12
  let c23 := -b.a23
  let c13 := -b.a13 - b.a12 * c23
  let c03 := -b.a03 - b.a01 * c13 - b.a02 * c23
  let c34 := -b.a34
  let c24 := -b.a24 - b.a23 * c34
  let c14 := -b.a14 - b.a12 * c24 - b.a13 * c34
  let c04 := -b.a04 - b.a01 * c14 - b.a02 * c24 - b.a03 * c34
  let c45 := -b.a45
  let c35 := -b.a35 - b.a34 * c45
  let c25 := -b.a25 - b.a23 * c35 - b.a24 * c45
  let c15 := -b.a15 - b.a12 * c25 - b.a13 * c35 - b.a14 * c45
  let c05 := -b.a05 - b.a01 * c15 - b.a02 * c25 - b.a03 * c35 - b.a04 * c45
  let c56 := -b.a56
  let c46 := -b.a46 - b.a45 * c56
  let c36 := -b.a36 - b.a34 * c46 - b.a35 * c56
  let c26 := -b.a26 - b.a23 * c36 - b.a24 * c46 - b.a25 * c56
  let c16 := -b.a16 - b.a12 * c26 - b.a13 * c36 - b.a14 * c46 - b.a15 * c56
  let c06 := -b.a06 - b.a01 * c16 - b.a02 * c26 - b.a03 * c36 - b.a04 * c46 - b.a05 * c56
  let c67 := -b.a67
  let c57 := -b.a57 - b.a56 * c67
  let c47 := -b.a47 - b.a45 * c57 - b.a46 * c67
  let c37 := -b.a37 - b.a34 * c47 - b.a35 * c57 - b.a36 * c67
  let c27 := -b.a27 - b.a23 * c37 - b.a24 * c47 - b.a25 * c57 - b.a26 * c67
  let c17 := -b.a17 - b.a12 * c27 - b.a13 * c37 - b.a14 * c47 - b.a15 * c57 - b.a16 * c67
  let c07 := -b.a07 - b.a01 * c17 - b.a02 * c27 - b.a03 * c37 - b.a04 * c47 - b.a05 * c57 - b.a06 * c67
  let c78 := -b.a78
  let c68 := -b.a68 - b.a67 * c78
  let c58 := -b.a58 - b.a56 * c68 - b.a57 * c78
  let c48 := -b.a48 - b.a45 * c58 - b.a46 * c68 - b.a47 * c78
  let c38 := -b.a38 - b.a34 * c48 - b.a35 * c58 - b.a36 * c68 - b.a37 * c78
  let c28 := -b.a28 - b.a23 * c38 - b.a24 * c48 - b.a25 * c58 - b.a26 * c68 - b.a27 * c78
  let c18 := -b.a18 - b.a12 * c28 - b.a13 * c38 - b.a14 * c48 - b.a15 * c58 - b.a16 * c68 - b.a17 * c78
  let c08 := -b.a08 - b.a01 * c18 - b.a02 * c28 - b.a03 * c38 - b.a04 * c48 - b.a05 * c58 - b.a06 * c68 - b.a07 * c78
  ⟨c01, c02, c12, c03, c13, c23, c04, c14, c24, c34, c05, c15, c25, c35, c45, c06, c16, c26, c36, c46, c56, c07, c17, c27, c37, c47, c57, c67, c08, c18, c28, c38, c48, c58, c68, c78⟩

def sign (neg : Bool) : R q := if neg then -1 else 1

def left (b : E q) (s : R q) : Color → E q
  | 0 => { b with
      a01 := b.a01 + s
      a02 := b.a02 + s * b.a12
      a03 := b.a03 + s * b.a13
      a04 := b.a04 + s * b.a14
      a05 := b.a05 + s * b.a15
      a06 := b.a06 + s * b.a16
      a07 := b.a07 + s * b.a17
      a08 := b.a08 + s * b.a18 }
  | 1 => { b with
      a12 := b.a12 + s
      a13 := b.a13 + s * b.a23
      a14 := b.a14 + s * b.a24
      a15 := b.a15 + s * b.a25
      a16 := b.a16 + s * b.a26
      a17 := b.a17 + s * b.a27
      a18 := b.a18 + s * b.a28 }
  | 2 => { b with
      a23 := b.a23 + s
      a24 := b.a24 + s * b.a34
      a25 := b.a25 + s * b.a35
      a26 := b.a26 + s * b.a36
      a27 := b.a27 + s * b.a37
      a28 := b.a28 + s * b.a38 }
  | 3 => { b with
      a34 := b.a34 + s
      a35 := b.a35 + s * b.a45
      a36 := b.a36 + s * b.a46
      a37 := b.a37 + s * b.a47
      a38 := b.a38 + s * b.a48 }
  | 4 => { b with
      a45 := b.a45 + s
      a46 := b.a46 + s * b.a56
      a47 := b.a47 + s * b.a57
      a48 := b.a48 + s * b.a58 }
  | 5 => { b with
      a56 := b.a56 + s
      a57 := b.a57 + s * b.a67
      a58 := b.a58 + s * b.a68 }
  | 6 => { b with
      a67 := b.a67 + s
      a68 := b.a68 + s * b.a78 }
  | 7 => { b with
      a78 := b.a78 + s }

def move (b : E q) (t : Step 7) := left b (sign t.2) t.1

def flip (s : Nat) (b : E q) : E q :=
  ⟨sign (s.testBit 0) * b.a01 * sign (s.testBit 1),
   sign (s.testBit 0) * b.a02 * sign (s.testBit 2),
   sign (s.testBit 1) * b.a12 * sign (s.testBit 2),
   sign (s.testBit 0) * b.a03 * sign (s.testBit 3),
   sign (s.testBit 1) * b.a13 * sign (s.testBit 3),
   sign (s.testBit 2) * b.a23 * sign (s.testBit 3),
   sign (s.testBit 0) * b.a04 * sign (s.testBit 4),
   sign (s.testBit 1) * b.a14 * sign (s.testBit 4),
   sign (s.testBit 2) * b.a24 * sign (s.testBit 4),
   sign (s.testBit 3) * b.a34 * sign (s.testBit 4),
   sign (s.testBit 0) * b.a05 * sign (s.testBit 5),
   sign (s.testBit 1) * b.a15 * sign (s.testBit 5),
   sign (s.testBit 2) * b.a25 * sign (s.testBit 5),
   sign (s.testBit 3) * b.a35 * sign (s.testBit 5),
   sign (s.testBit 4) * b.a45 * sign (s.testBit 5),
   sign (s.testBit 0) * b.a06 * sign (s.testBit 6),
   sign (s.testBit 1) * b.a16 * sign (s.testBit 6),
   sign (s.testBit 2) * b.a26 * sign (s.testBit 6),
   sign (s.testBit 3) * b.a36 * sign (s.testBit 6),
   sign (s.testBit 4) * b.a46 * sign (s.testBit 6),
   sign (s.testBit 5) * b.a56 * sign (s.testBit 6),
   sign (s.testBit 0) * b.a07 * sign (s.testBit 7),
   sign (s.testBit 1) * b.a17 * sign (s.testBit 7),
   sign (s.testBit 2) * b.a27 * sign (s.testBit 7),
   sign (s.testBit 3) * b.a37 * sign (s.testBit 7),
   sign (s.testBit 4) * b.a47 * sign (s.testBit 7),
   sign (s.testBit 5) * b.a57 * sign (s.testBit 7),
   sign (s.testBit 6) * b.a67 * sign (s.testBit 7),
   sign (s.testBit 0) * b.a08,
   sign (s.testBit 1) * b.a18,
   sign (s.testBit 2) * b.a28,
   sign (s.testBit 3) * b.a38,
   sign (s.testBit 4) * b.a48,
   sign (s.testBit 5) * b.a58,
   sign (s.testBit 6) * b.a68,
   sign (s.testBit 7) * b.a78⟩

def weight (b : E q) :=
  let wt (x : R q) := min x.val (q+1-x.val)
  wt b.a01 + wt b.a02 + wt b.a03 + wt b.a04 + wt b.a05 + wt b.a06 + wt b.a07 +
    3*(wt b.a12 + wt b.a13 + wt b.a23 + wt b.a14 + wt b.a24 + wt b.a34 + wt b.a15 + wt b.a25 + wt b.a35 + wt b.a45 + wt b.a16 + wt b.a26 + wt b.a36 + wt b.a46 + wt b.a56 + wt b.a17 + wt b.a27 + wt b.a37 + wt b.a47 + wt b.a57 + wt b.a67)

def shade (b : E q) : Nat :=
  (b.a01+b.a12+b.a23+b.a34+b.a45+b.a56+b.a67+b.a78).val % 2

def ops (q : Nat) : Ops 7 q (E q) where
  zero := zero
  col := col
  row := row
  block := block
  join := join q
  column := column q
  normal := normal q
  read := read q
  move := move
  inv := inv
  mul := mul
  mirror := mirror
  flip := flip
  top := top
  first := first q
  withRow := withRow
  withCorner := withCorner
  weight := weight
  shade := shade

end UnitriangularModularDiameter.Exact.Frames.SizeNine
