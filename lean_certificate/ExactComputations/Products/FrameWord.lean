module

public import FrameProducts

/-! # Single-word products and addresses for small odd moduli -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

/-- A residue of a short scalar product fits in one radix digit. -/
@[inline] def residue {q : Nat} (h : q ≤ 4) (x : UInt64) : Fin (q+1) :=
  ⟨(x % UInt64.ofNat (q+1)).toNat, by
    rw [UInt64.toNat_mod,UInt64.toNat_ofNat_of_lt' (show q+1 < UInt64.size by
      unfold UInt64.size; omega)]
    exact Nat.mod_lt _ (Nat.succ_pos _)⟩

@[inline] def dot0 {m : Nat} (x y : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val

@[inline] def dot1 {m : Nat} (x y a1 b1 : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val + UInt64.ofNat a1.val*UInt64.ofNat b1.val

@[inline] def dot2 {m : Nat} (x y a1 b1 a2 b2 : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val + UInt64.ofNat a1.val*UInt64.ofNat b1.val + UInt64.ofNat a2.val*UInt64.ofNat b2.val

@[inline] def dot3 {m : Nat} (x y a1 b1 a2 b2 a3 b3 : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val + UInt64.ofNat a1.val*UInt64.ofNat b1.val + UInt64.ofNat a2.val*UInt64.ofNat b2.val + UInt64.ofNat a3.val*UInt64.ofNat b3.val

@[inline] def dot4 {m : Nat} (x y a1 b1 a2 b2 a3 b3 a4 b4 : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val + UInt64.ofNat a1.val*UInt64.ofNat b1.val + UInt64.ofNat a2.val*UInt64.ofNat b2.val + UInt64.ofNat a3.val*UInt64.ofNat b3.val + UInt64.ofNat a4.val*UInt64.ofNat b4.val

@[inline] def dot5 {m : Nat} (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val + UInt64.ofNat a1.val*UInt64.ofNat b1.val + UInt64.ofNat a2.val*UInt64.ofNat b2.val + UInt64.ofNat a3.val*UInt64.ofNat b3.val + UInt64.ofNat a4.val*UInt64.ofNat b4.val + UInt64.ofNat a5.val*UInt64.ofNat b5.val

@[inline] def dot6 {m : Nat} (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val + UInt64.ofNat a1.val*UInt64.ofNat b1.val + UInt64.ofNat a2.val*UInt64.ofNat b2.val + UInt64.ofNat a3.val*UInt64.ofNat b3.val + UInt64.ofNat a4.val*UInt64.ofNat b4.val + UInt64.ofNat a5.val*UInt64.ofNat b5.val + UInt64.ofNat a6.val*UInt64.ofNat b6.val

@[inline] def dot7 {m : Nat} (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : Fin m) :=
  UInt64.ofNat x.val + UInt64.ofNat y.val + UInt64.ofNat a1.val*UInt64.ofNat b1.val + UInt64.ofNat a2.val*UInt64.ofNat b2.val + UInt64.ofNat a3.val*UInt64.ofNat b3.val + UInt64.ofNat a4.val*UInt64.ofNat b4.val + UInt64.ofNat a5.val*UInt64.ofNat b5.val + UInt64.ofNat a6.val*UInt64.ofNat b6.val + UInt64.ofNat a7.val*UInt64.ofNat b7.val

namespace SizeSeven

variable {q : Nat}

@[inline] def wordRow (b u : E q) :=
  ((dot0 b.a01 u.a01 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a02 u.a02 b.a01 u.a12 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a03 u.a03 b.a01 u.a13 b.a02 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a04 u.a04 b.a01 u.a14 b.a02 u.a24 b.a03 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a05 u.a05 b.a01 u.a15 b.a02 u.a25 b.a03 u.a35 b.a04 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))).toNat

@[inline] def wordBlock (b u : E q) :=
  ((dot0 b.a12 u.a12 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a13 u.a13 b.a12 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a23 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a14 u.a14 b.a12 u.a24 b.a13 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a24 u.a24 b.a23 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a34 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a15 u.a15 b.a12 u.a25 b.a13 u.a35 b.a14 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a25 u.a25 b.a23 u.a35 b.a24 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a35 u.a35 b.a34 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a45 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))))))).toNat

@[inline] def wordCol (b u : E q) :=
  ((dot5 b.a06 u.a06 b.a01 u.a16 b.a02 u.a26 b.a03 u.a36 b.a04 u.a46 b.a05 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a16 u.a16 b.a12 u.a26 b.a13 u.a36 b.a14 u.a46 b.a15 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a26 u.a26 b.a23 u.a36 b.a24 u.a46 b.a25 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a36 u.a36 b.a34 u.a46 b.a35 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a46 u.a46 b.a45 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a56 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))).toNat

@[inline] def wordMul (h : q ≤ 4) (b u : E q) : E q :=
  ⟨residue h (dot0 b.a01 u.a01),
   residue h (dot1 b.a02 u.a02 b.a01 u.a12),
   residue h (dot0 b.a12 u.a12),
   residue h (dot2 b.a03 u.a03 b.a01 u.a13 b.a02 u.a23),
   residue h (dot1 b.a13 u.a13 b.a12 u.a23),
   residue h (dot0 b.a23 u.a23),
   residue h (dot3 b.a04 u.a04 b.a01 u.a14 b.a02 u.a24 b.a03 u.a34),
   residue h (dot2 b.a14 u.a14 b.a12 u.a24 b.a13 u.a34),
   residue h (dot1 b.a24 u.a24 b.a23 u.a34),
   residue h (dot0 b.a34 u.a34),
   residue h (dot4 b.a05 u.a05 b.a01 u.a15 b.a02 u.a25 b.a03 u.a35 b.a04 u.a45),
   residue h (dot3 b.a15 u.a15 b.a12 u.a25 b.a13 u.a35 b.a14 u.a45),
   residue h (dot2 b.a25 u.a25 b.a23 u.a35 b.a24 u.a45),
   residue h (dot1 b.a35 u.a35 b.a34 u.a45),
   residue h (dot0 b.a45 u.a45),
   residue h (dot5 b.a06 u.a06 b.a01 u.a16 b.a02 u.a26 b.a03 u.a36 b.a04 u.a46 b.a05 u.a56),
   residue h (dot4 b.a16 u.a16 b.a12 u.a26 b.a13 u.a36 b.a14 u.a46 b.a15 u.a56),
   residue h (dot3 b.a26 u.a26 b.a23 u.a36 b.a24 u.a46 b.a25 u.a56),
   residue h (dot2 b.a36 u.a36 b.a34 u.a46 b.a35 u.a56),
   residue h (dot1 b.a46 u.a46 b.a45 u.a56),
   residue h (dot0 b.a56 u.a56)⟩

def quinaryProducts : Relay.Arithmetic (E 4) :=
  ⟨fun b u => wordRow b u, fun b u => wordBlock b u, fun b u => wordCol b u,
    fun b u => wordMul (by decide) b u⟩

end SizeSeven

namespace SizeEight

variable {q : Nat}

@[inline] def wordRow (b u : E q) :=
  ((dot0 b.a01 u.a01 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a02 u.a02 b.a01 u.a12 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a03 u.a03 b.a01 u.a13 b.a02 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a04 u.a04 b.a01 u.a14 b.a02 u.a24 b.a03 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a05 u.a05 b.a01 u.a15 b.a02 u.a25 b.a03 u.a35 b.a04 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot5 b.a06 u.a06 b.a01 u.a16 b.a02 u.a26 b.a03 u.a36 b.a04 u.a46 b.a05 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))).toNat

@[inline] def wordBlock (b u : E q) :=
  ((dot0 b.a12 u.a12 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a13 u.a13 b.a12 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a23 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a14 u.a14 b.a12 u.a24 b.a13 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a24 u.a24 b.a23 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a34 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a15 u.a15 b.a12 u.a25 b.a13 u.a35 b.a14 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a25 u.a25 b.a23 u.a35 b.a24 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a35 u.a35 b.a34 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a45 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a16 u.a16 b.a12 u.a26 b.a13 u.a36 b.a14 u.a46 b.a15 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a26 u.a26 b.a23 u.a36 b.a24 u.a46 b.a25 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a36 u.a36 b.a34 u.a46 b.a35 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a46 u.a46 b.a45 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a56 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))))))))))).toNat

@[inline] def wordCol (b u : E q) :=
  ((dot6 b.a07 u.a07 b.a01 u.a17 b.a02 u.a27 b.a03 u.a37 b.a04 u.a47 b.a05 u.a57 b.a06 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot5 b.a17 u.a17 b.a12 u.a27 b.a13 u.a37 b.a14 u.a47 b.a15 u.a57 b.a16 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a27 u.a27 b.a23 u.a37 b.a24 u.a47 b.a25 u.a57 b.a26 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a37 u.a37 b.a34 u.a47 b.a35 u.a57 b.a36 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a47 u.a47 b.a45 u.a57 b.a46 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a57 u.a57 b.a56 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a67 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))).toNat

@[inline] def wordMul (h : q ≤ 4) (b u : E q) : E q :=
  ⟨residue h (dot0 b.a01 u.a01),
   residue h (dot1 b.a02 u.a02 b.a01 u.a12),
   residue h (dot0 b.a12 u.a12),
   residue h (dot2 b.a03 u.a03 b.a01 u.a13 b.a02 u.a23),
   residue h (dot1 b.a13 u.a13 b.a12 u.a23),
   residue h (dot0 b.a23 u.a23),
   residue h (dot3 b.a04 u.a04 b.a01 u.a14 b.a02 u.a24 b.a03 u.a34),
   residue h (dot2 b.a14 u.a14 b.a12 u.a24 b.a13 u.a34),
   residue h (dot1 b.a24 u.a24 b.a23 u.a34),
   residue h (dot0 b.a34 u.a34),
   residue h (dot4 b.a05 u.a05 b.a01 u.a15 b.a02 u.a25 b.a03 u.a35 b.a04 u.a45),
   residue h (dot3 b.a15 u.a15 b.a12 u.a25 b.a13 u.a35 b.a14 u.a45),
   residue h (dot2 b.a25 u.a25 b.a23 u.a35 b.a24 u.a45),
   residue h (dot1 b.a35 u.a35 b.a34 u.a45),
   residue h (dot0 b.a45 u.a45),
   residue h (dot5 b.a06 u.a06 b.a01 u.a16 b.a02 u.a26 b.a03 u.a36 b.a04 u.a46 b.a05 u.a56),
   residue h (dot4 b.a16 u.a16 b.a12 u.a26 b.a13 u.a36 b.a14 u.a46 b.a15 u.a56),
   residue h (dot3 b.a26 u.a26 b.a23 u.a36 b.a24 u.a46 b.a25 u.a56),
   residue h (dot2 b.a36 u.a36 b.a34 u.a46 b.a35 u.a56),
   residue h (dot1 b.a46 u.a46 b.a45 u.a56),
   residue h (dot0 b.a56 u.a56),
   residue h (dot6 b.a07 u.a07 b.a01 u.a17 b.a02 u.a27 b.a03 u.a37 b.a04 u.a47 b.a05 u.a57 b.a06 u.a67),
   residue h (dot5 b.a17 u.a17 b.a12 u.a27 b.a13 u.a37 b.a14 u.a47 b.a15 u.a57 b.a16 u.a67),
   residue h (dot4 b.a27 u.a27 b.a23 u.a37 b.a24 u.a47 b.a25 u.a57 b.a26 u.a67),
   residue h (dot3 b.a37 u.a37 b.a34 u.a47 b.a35 u.a57 b.a36 u.a67),
   residue h (dot2 b.a47 u.a47 b.a45 u.a57 b.a46 u.a67),
   residue h (dot1 b.a57 u.a57 b.a56 u.a67),
   residue h (dot0 b.a67 u.a67)⟩

def ternaryProducts : Relay.Arithmetic (E 2) :=
  ⟨fun b u => wordRow b u, fun b u => wordBlock b u, fun b u => wordCol b u,
    fun b u => wordMul (by decide) b u⟩

def quinaryProducts : Relay.Arithmetic (E 4) :=
  ⟨fun b u => wordRow b u, fun b u => wordBlock b u, fun b u => wordCol b u,
    fun b u => wordMul (by decide) b u⟩

end SizeEight

namespace SizeNine

variable {q : Nat}

@[inline] def wordRow (b u : E q) :=
  ((dot0 b.a01 u.a01 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a02 u.a02 b.a01 u.a12 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a03 u.a03 b.a01 u.a13 b.a02 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a04 u.a04 b.a01 u.a14 b.a02 u.a24 b.a03 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a05 u.a05 b.a01 u.a15 b.a02 u.a25 b.a03 u.a35 b.a04 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot5 b.a06 u.a06 b.a01 u.a16 b.a02 u.a26 b.a03 u.a36 b.a04 u.a46 b.a05 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot6 b.a07 u.a07 b.a01 u.a17 b.a02 u.a27 b.a03 u.a37 b.a04 u.a47 b.a05 u.a57 b.a06 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))).toNat

@[inline] def wordBlock (b u : E q) :=
  ((dot0 b.a12 u.a12 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a13 u.a13 b.a12 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a23 u.a23 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a14 u.a14 b.a12 u.a24 b.a13 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a24 u.a24 b.a23 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a34 u.a34 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a15 u.a15 b.a12 u.a25 b.a13 u.a35 b.a14 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a25 u.a25 b.a23 u.a35 b.a24 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a35 u.a35 b.a34 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a45 u.a45 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a16 u.a16 b.a12 u.a26 b.a13 u.a36 b.a14 u.a46 b.a15 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a26 u.a26 b.a23 u.a36 b.a24 u.a46 b.a25 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a36 u.a36 b.a34 u.a46 b.a35 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a46 u.a46 b.a45 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a56 u.a56 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot5 b.a17 u.a17 b.a12 u.a27 b.a13 u.a37 b.a14 u.a47 b.a15 u.a57 b.a16 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a27 u.a27 b.a23 u.a37 b.a24 u.a47 b.a25 u.a57 b.a26 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a37 u.a37 b.a34 u.a47 b.a35 u.a57 b.a36 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a47 u.a47 b.a45 u.a57 b.a46 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a57 u.a57 b.a56 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a67 u.a67 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0)))))))))))))))))))))).toNat

@[inline] def wordCol (b u : E q) :=
  ((dot7 b.a08 u.a08 b.a01 u.a18 b.a02 u.a28 b.a03 u.a38 b.a04 u.a48 b.a05 u.a58 b.a06 u.a68 b.a07 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot6 b.a18 u.a18 b.a12 u.a28 b.a13 u.a38 b.a14 u.a48 b.a15 u.a58 b.a16 u.a68 b.a17 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot5 b.a28 u.a28 b.a23 u.a38 b.a24 u.a48 b.a25 u.a58 b.a26 u.a68 b.a27 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot4 b.a38 u.a38 b.a34 u.a48 b.a35 u.a58 b.a36 u.a68 b.a37 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot3 b.a48 u.a48 b.a45 u.a58 b.a46 u.a68 b.a47 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot2 b.a58 u.a58 b.a56 u.a68 b.a57 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot1 b.a68 u.a68 b.a67 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    (dot0 b.a78 u.a78 % UInt64.ofNat (q+1) + UInt64.ofNat (q+1) *
    UInt64.ofNat 0))))))))).toNat

@[inline] def wordMul (h : q ≤ 4) (b u : E q) : E q :=
  ⟨residue h (dot0 b.a01 u.a01),
   residue h (dot1 b.a02 u.a02 b.a01 u.a12),
   residue h (dot0 b.a12 u.a12),
   residue h (dot2 b.a03 u.a03 b.a01 u.a13 b.a02 u.a23),
   residue h (dot1 b.a13 u.a13 b.a12 u.a23),
   residue h (dot0 b.a23 u.a23),
   residue h (dot3 b.a04 u.a04 b.a01 u.a14 b.a02 u.a24 b.a03 u.a34),
   residue h (dot2 b.a14 u.a14 b.a12 u.a24 b.a13 u.a34),
   residue h (dot1 b.a24 u.a24 b.a23 u.a34),
   residue h (dot0 b.a34 u.a34),
   residue h (dot4 b.a05 u.a05 b.a01 u.a15 b.a02 u.a25 b.a03 u.a35 b.a04 u.a45),
   residue h (dot3 b.a15 u.a15 b.a12 u.a25 b.a13 u.a35 b.a14 u.a45),
   residue h (dot2 b.a25 u.a25 b.a23 u.a35 b.a24 u.a45),
   residue h (dot1 b.a35 u.a35 b.a34 u.a45),
   residue h (dot0 b.a45 u.a45),
   residue h (dot5 b.a06 u.a06 b.a01 u.a16 b.a02 u.a26 b.a03 u.a36 b.a04 u.a46 b.a05 u.a56),
   residue h (dot4 b.a16 u.a16 b.a12 u.a26 b.a13 u.a36 b.a14 u.a46 b.a15 u.a56),
   residue h (dot3 b.a26 u.a26 b.a23 u.a36 b.a24 u.a46 b.a25 u.a56),
   residue h (dot2 b.a36 u.a36 b.a34 u.a46 b.a35 u.a56),
   residue h (dot1 b.a46 u.a46 b.a45 u.a56),
   residue h (dot0 b.a56 u.a56),
   residue h (dot6 b.a07 u.a07 b.a01 u.a17 b.a02 u.a27 b.a03 u.a37 b.a04 u.a47 b.a05 u.a57 b.a06 u.a67),
   residue h (dot5 b.a17 u.a17 b.a12 u.a27 b.a13 u.a37 b.a14 u.a47 b.a15 u.a57 b.a16 u.a67),
   residue h (dot4 b.a27 u.a27 b.a23 u.a37 b.a24 u.a47 b.a25 u.a57 b.a26 u.a67),
   residue h (dot3 b.a37 u.a37 b.a34 u.a47 b.a35 u.a57 b.a36 u.a67),
   residue h (dot2 b.a47 u.a47 b.a45 u.a57 b.a46 u.a67),
   residue h (dot1 b.a57 u.a57 b.a56 u.a67),
   residue h (dot0 b.a67 u.a67),
   residue h (dot7 b.a08 u.a08 b.a01 u.a18 b.a02 u.a28 b.a03 u.a38 b.a04 u.a48 b.a05 u.a58 b.a06 u.a68 b.a07 u.a78),
   residue h (dot6 b.a18 u.a18 b.a12 u.a28 b.a13 u.a38 b.a14 u.a48 b.a15 u.a58 b.a16 u.a68 b.a17 u.a78),
   residue h (dot5 b.a28 u.a28 b.a23 u.a38 b.a24 u.a48 b.a25 u.a58 b.a26 u.a68 b.a27 u.a78),
   residue h (dot4 b.a38 u.a38 b.a34 u.a48 b.a35 u.a58 b.a36 u.a68 b.a37 u.a78),
   residue h (dot3 b.a48 u.a48 b.a45 u.a58 b.a46 u.a68 b.a47 u.a78),
   residue h (dot2 b.a58 u.a58 b.a56 u.a68 b.a57 u.a78),
   residue h (dot1 b.a68 u.a68 b.a67 u.a78),
   residue h (dot0 b.a78 u.a78)⟩

def ternaryProducts : Relay.Arithmetic (E 2) :=
  ⟨fun b u => wordRow b u, fun b u => wordBlock b u, fun b u => wordCol b u,
    fun b u => wordMul (by decide) b u⟩

end SizeNine

end UnitriangularModularDiameter.Exact.Frames
