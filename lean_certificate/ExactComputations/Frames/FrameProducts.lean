module

public import FrameQuick
public import FrameSeven
public import FrameEight
public import FrameNine

/-! # Row and column products with one reduction per entry -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

namespace SizeSeven

variable {q : Nat}

def lineProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a01.val + u.a01.val))
    (pushDigit (head (q := q) (b.a02.val + u.a02.val + b.a01.val*u.a12.val))
    (pushDigit (head (q := q) (b.a03.val + u.a03.val + b.a01.val*u.a13.val + b.a02.val*u.a23.val))
    (pushDigit (head (q := q) (b.a04.val + u.a04.val + b.a01.val*u.a14.val + b.a02.val*u.a24.val + b.a03.val*u.a34.val))
    (pushDigit (head (q := q) (b.a05.val + u.a05.val + b.a01.val*u.a15.val + b.a02.val*u.a25.val + b.a03.val*u.a35.val + b.a04.val*u.a45.val)) 0))))

def innerProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a12.val + u.a12.val))
    (pushDigit (head (q := q) (b.a13.val + u.a13.val + b.a12.val*u.a23.val))
    (pushDigit (head (q := q) (b.a23.val + u.a23.val))
    (pushDigit (head (q := q) (b.a14.val + u.a14.val + b.a12.val*u.a24.val + b.a13.val*u.a34.val))
    (pushDigit (head (q := q) (b.a24.val + u.a24.val + b.a23.val*u.a34.val))
    (pushDigit (head (q := q) (b.a34.val + u.a34.val))
    (pushDigit (head (q := q) (b.a15.val + u.a15.val + b.a12.val*u.a25.val + b.a13.val*u.a35.val + b.a14.val*u.a45.val))
    (pushDigit (head (q := q) (b.a25.val + u.a25.val + b.a23.val*u.a35.val + b.a24.val*u.a45.val))
    (pushDigit (head (q := q) (b.a35.val + u.a35.val + b.a34.val*u.a45.val))
    (pushDigit (head (q := q) (b.a45.val + u.a45.val)) 0)))))))))

def endProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a06.val + u.a06.val + b.a01.val*u.a16.val + b.a02.val*u.a26.val + b.a03.val*u.a36.val + b.a04.val*u.a46.val + b.a05.val*u.a56.val))
    (pushDigit (head (q := q) (b.a16.val + u.a16.val + b.a12.val*u.a26.val + b.a13.val*u.a36.val + b.a14.val*u.a46.val + b.a15.val*u.a56.val))
    (pushDigit (head (q := q) (b.a26.val + u.a26.val + b.a23.val*u.a36.val + b.a24.val*u.a46.val + b.a25.val*u.a56.val))
    (pushDigit (head (q := q) (b.a36.val + u.a36.val + b.a34.val*u.a46.val + b.a35.val*u.a56.val))
    (pushDigit (head (q := q) (b.a46.val + u.a46.val + b.a45.val*u.a56.val))
    (pushDigit (head (q := q) (b.a56.val + u.a56.val)) 0)))))

def combine (b u : E q) : E q :=
  ⟨head (q := q) (b.a01.val + u.a01.val),
   head (q := q) (b.a02.val + u.a02.val + b.a01.val*u.a12.val),
   head (q := q) (b.a12.val + u.a12.val),
   head (q := q) (b.a03.val + u.a03.val + b.a01.val*u.a13.val + b.a02.val*u.a23.val),
   head (q := q) (b.a13.val + u.a13.val + b.a12.val*u.a23.val),
   head (q := q) (b.a23.val + u.a23.val),
   head (q := q) (b.a04.val + u.a04.val + b.a01.val*u.a14.val + b.a02.val*u.a24.val + b.a03.val*u.a34.val),
   head (q := q) (b.a14.val + u.a14.val + b.a12.val*u.a24.val + b.a13.val*u.a34.val),
   head (q := q) (b.a24.val + u.a24.val + b.a23.val*u.a34.val),
   head (q := q) (b.a34.val + u.a34.val),
   head (q := q) (b.a05.val + u.a05.val + b.a01.val*u.a15.val + b.a02.val*u.a25.val + b.a03.val*u.a35.val + b.a04.val*u.a45.val),
   head (q := q) (b.a15.val + u.a15.val + b.a12.val*u.a25.val + b.a13.val*u.a35.val + b.a14.val*u.a45.val),
   head (q := q) (b.a25.val + u.a25.val + b.a23.val*u.a35.val + b.a24.val*u.a45.val),
   head (q := q) (b.a35.val + u.a35.val + b.a34.val*u.a45.val),
   head (q := q) (b.a45.val + u.a45.val),
   head (q := q) (b.a06.val + u.a06.val + b.a01.val*u.a16.val + b.a02.val*u.a26.val + b.a03.val*u.a36.val + b.a04.val*u.a46.val + b.a05.val*u.a56.val),
   head (q := q) (b.a16.val + u.a16.val + b.a12.val*u.a26.val + b.a13.val*u.a36.val + b.a14.val*u.a46.val + b.a15.val*u.a56.val),
   head (q := q) (b.a26.val + u.a26.val + b.a23.val*u.a36.val + b.a24.val*u.a46.val + b.a25.val*u.a56.val),
   head (q := q) (b.a36.val + u.a36.val + b.a34.val*u.a46.val + b.a35.val*u.a56.val),
   head (q := q) (b.a46.val + u.a46.val + b.a45.val*u.a56.val),
   head (q := q) (b.a56.val + u.a56.val)⟩

def products (q : Nat) : Relay.Arithmetic (E q) :=
  ⟨lineProduct,innerProduct,endProduct,combine⟩

end SizeSeven

namespace SizeEight

variable {q : Nat}

def lineProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a01.val + u.a01.val))
    (pushDigit (head (q := q) (b.a02.val + u.a02.val + b.a01.val*u.a12.val))
    (pushDigit (head (q := q) (b.a03.val + u.a03.val + b.a01.val*u.a13.val + b.a02.val*u.a23.val))
    (pushDigit (head (q := q) (b.a04.val + u.a04.val + b.a01.val*u.a14.val + b.a02.val*u.a24.val + b.a03.val*u.a34.val))
    (pushDigit (head (q := q) (b.a05.val + u.a05.val + b.a01.val*u.a15.val + b.a02.val*u.a25.val + b.a03.val*u.a35.val + b.a04.val*u.a45.val))
    (pushDigit (head (q := q) (b.a06.val + u.a06.val + b.a01.val*u.a16.val + b.a02.val*u.a26.val + b.a03.val*u.a36.val + b.a04.val*u.a46.val + b.a05.val*u.a56.val)) 0)))))

def innerProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a12.val + u.a12.val))
    (pushDigit (head (q := q) (b.a13.val + u.a13.val + b.a12.val*u.a23.val))
    (pushDigit (head (q := q) (b.a23.val + u.a23.val))
    (pushDigit (head (q := q) (b.a14.val + u.a14.val + b.a12.val*u.a24.val + b.a13.val*u.a34.val))
    (pushDigit (head (q := q) (b.a24.val + u.a24.val + b.a23.val*u.a34.val))
    (pushDigit (head (q := q) (b.a34.val + u.a34.val))
    (pushDigit (head (q := q) (b.a15.val + u.a15.val + b.a12.val*u.a25.val + b.a13.val*u.a35.val + b.a14.val*u.a45.val))
    (pushDigit (head (q := q) (b.a25.val + u.a25.val + b.a23.val*u.a35.val + b.a24.val*u.a45.val))
    (pushDigit (head (q := q) (b.a35.val + u.a35.val + b.a34.val*u.a45.val))
    (pushDigit (head (q := q) (b.a45.val + u.a45.val))
    (pushDigit (head (q := q) (b.a16.val + u.a16.val + b.a12.val*u.a26.val + b.a13.val*u.a36.val + b.a14.val*u.a46.val + b.a15.val*u.a56.val))
    (pushDigit (head (q := q) (b.a26.val + u.a26.val + b.a23.val*u.a36.val + b.a24.val*u.a46.val + b.a25.val*u.a56.val))
    (pushDigit (head (q := q) (b.a36.val + u.a36.val + b.a34.val*u.a46.val + b.a35.val*u.a56.val))
    (pushDigit (head (q := q) (b.a46.val + u.a46.val + b.a45.val*u.a56.val))
    (pushDigit (head (q := q) (b.a56.val + u.a56.val)) 0))))))))))))))

def endProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a07.val + u.a07.val + b.a01.val*u.a17.val + b.a02.val*u.a27.val + b.a03.val*u.a37.val + b.a04.val*u.a47.val + b.a05.val*u.a57.val + b.a06.val*u.a67.val))
    (pushDigit (head (q := q) (b.a17.val + u.a17.val + b.a12.val*u.a27.val + b.a13.val*u.a37.val + b.a14.val*u.a47.val + b.a15.val*u.a57.val + b.a16.val*u.a67.val))
    (pushDigit (head (q := q) (b.a27.val + u.a27.val + b.a23.val*u.a37.val + b.a24.val*u.a47.val + b.a25.val*u.a57.val + b.a26.val*u.a67.val))
    (pushDigit (head (q := q) (b.a37.val + u.a37.val + b.a34.val*u.a47.val + b.a35.val*u.a57.val + b.a36.val*u.a67.val))
    (pushDigit (head (q := q) (b.a47.val + u.a47.val + b.a45.val*u.a57.val + b.a46.val*u.a67.val))
    (pushDigit (head (q := q) (b.a57.val + u.a57.val + b.a56.val*u.a67.val))
    (pushDigit (head (q := q) (b.a67.val + u.a67.val)) 0))))))

def combine (b u : E q) : E q :=
  ⟨head (q := q) (b.a01.val + u.a01.val),
   head (q := q) (b.a02.val + u.a02.val + b.a01.val*u.a12.val),
   head (q := q) (b.a12.val + u.a12.val),
   head (q := q) (b.a03.val + u.a03.val + b.a01.val*u.a13.val + b.a02.val*u.a23.val),
   head (q := q) (b.a13.val + u.a13.val + b.a12.val*u.a23.val),
   head (q := q) (b.a23.val + u.a23.val),
   head (q := q) (b.a04.val + u.a04.val + b.a01.val*u.a14.val + b.a02.val*u.a24.val + b.a03.val*u.a34.val),
   head (q := q) (b.a14.val + u.a14.val + b.a12.val*u.a24.val + b.a13.val*u.a34.val),
   head (q := q) (b.a24.val + u.a24.val + b.a23.val*u.a34.val),
   head (q := q) (b.a34.val + u.a34.val),
   head (q := q) (b.a05.val + u.a05.val + b.a01.val*u.a15.val + b.a02.val*u.a25.val + b.a03.val*u.a35.val + b.a04.val*u.a45.val),
   head (q := q) (b.a15.val + u.a15.val + b.a12.val*u.a25.val + b.a13.val*u.a35.val + b.a14.val*u.a45.val),
   head (q := q) (b.a25.val + u.a25.val + b.a23.val*u.a35.val + b.a24.val*u.a45.val),
   head (q := q) (b.a35.val + u.a35.val + b.a34.val*u.a45.val),
   head (q := q) (b.a45.val + u.a45.val),
   head (q := q) (b.a06.val + u.a06.val + b.a01.val*u.a16.val + b.a02.val*u.a26.val + b.a03.val*u.a36.val + b.a04.val*u.a46.val + b.a05.val*u.a56.val),
   head (q := q) (b.a16.val + u.a16.val + b.a12.val*u.a26.val + b.a13.val*u.a36.val + b.a14.val*u.a46.val + b.a15.val*u.a56.val),
   head (q := q) (b.a26.val + u.a26.val + b.a23.val*u.a36.val + b.a24.val*u.a46.val + b.a25.val*u.a56.val),
   head (q := q) (b.a36.val + u.a36.val + b.a34.val*u.a46.val + b.a35.val*u.a56.val),
   head (q := q) (b.a46.val + u.a46.val + b.a45.val*u.a56.val),
   head (q := q) (b.a56.val + u.a56.val),
   head (q := q) (b.a07.val + u.a07.val + b.a01.val*u.a17.val + b.a02.val*u.a27.val + b.a03.val*u.a37.val + b.a04.val*u.a47.val + b.a05.val*u.a57.val + b.a06.val*u.a67.val),
   head (q := q) (b.a17.val + u.a17.val + b.a12.val*u.a27.val + b.a13.val*u.a37.val + b.a14.val*u.a47.val + b.a15.val*u.a57.val + b.a16.val*u.a67.val),
   head (q := q) (b.a27.val + u.a27.val + b.a23.val*u.a37.val + b.a24.val*u.a47.val + b.a25.val*u.a57.val + b.a26.val*u.a67.val),
   head (q := q) (b.a37.val + u.a37.val + b.a34.val*u.a47.val + b.a35.val*u.a57.val + b.a36.val*u.a67.val),
   head (q := q) (b.a47.val + u.a47.val + b.a45.val*u.a57.val + b.a46.val*u.a67.val),
   head (q := q) (b.a57.val + u.a57.val + b.a56.val*u.a67.val),
   head (q := q) (b.a67.val + u.a67.val)⟩

def products (q : Nat) : Relay.Arithmetic (E q) :=
  ⟨lineProduct,innerProduct,endProduct,combine⟩

end SizeEight

namespace SizeNine

variable {q : Nat}

def lineProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a01.val + u.a01.val))
    (pushDigit (head (q := q) (b.a02.val + u.a02.val + b.a01.val*u.a12.val))
    (pushDigit (head (q := q) (b.a03.val + u.a03.val + b.a01.val*u.a13.val + b.a02.val*u.a23.val))
    (pushDigit (head (q := q) (b.a04.val + u.a04.val + b.a01.val*u.a14.val + b.a02.val*u.a24.val + b.a03.val*u.a34.val))
    (pushDigit (head (q := q) (b.a05.val + u.a05.val + b.a01.val*u.a15.val + b.a02.val*u.a25.val + b.a03.val*u.a35.val + b.a04.val*u.a45.val))
    (pushDigit (head (q := q) (b.a06.val + u.a06.val + b.a01.val*u.a16.val + b.a02.val*u.a26.val + b.a03.val*u.a36.val + b.a04.val*u.a46.val + b.a05.val*u.a56.val))
    (pushDigit (head (q := q) (b.a07.val + u.a07.val + b.a01.val*u.a17.val + b.a02.val*u.a27.val + b.a03.val*u.a37.val + b.a04.val*u.a47.val + b.a05.val*u.a57.val + b.a06.val*u.a67.val)) 0))))))

def innerProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a12.val + u.a12.val))
    (pushDigit (head (q := q) (b.a13.val + u.a13.val + b.a12.val*u.a23.val))
    (pushDigit (head (q := q) (b.a23.val + u.a23.val))
    (pushDigit (head (q := q) (b.a14.val + u.a14.val + b.a12.val*u.a24.val + b.a13.val*u.a34.val))
    (pushDigit (head (q := q) (b.a24.val + u.a24.val + b.a23.val*u.a34.val))
    (pushDigit (head (q := q) (b.a34.val + u.a34.val))
    (pushDigit (head (q := q) (b.a15.val + u.a15.val + b.a12.val*u.a25.val + b.a13.val*u.a35.val + b.a14.val*u.a45.val))
    (pushDigit (head (q := q) (b.a25.val + u.a25.val + b.a23.val*u.a35.val + b.a24.val*u.a45.val))
    (pushDigit (head (q := q) (b.a35.val + u.a35.val + b.a34.val*u.a45.val))
    (pushDigit (head (q := q) (b.a45.val + u.a45.val))
    (pushDigit (head (q := q) (b.a16.val + u.a16.val + b.a12.val*u.a26.val + b.a13.val*u.a36.val + b.a14.val*u.a46.val + b.a15.val*u.a56.val))
    (pushDigit (head (q := q) (b.a26.val + u.a26.val + b.a23.val*u.a36.val + b.a24.val*u.a46.val + b.a25.val*u.a56.val))
    (pushDigit (head (q := q) (b.a36.val + u.a36.val + b.a34.val*u.a46.val + b.a35.val*u.a56.val))
    (pushDigit (head (q := q) (b.a46.val + u.a46.val + b.a45.val*u.a56.val))
    (pushDigit (head (q := q) (b.a56.val + u.a56.val))
    (pushDigit (head (q := q) (b.a17.val + u.a17.val + b.a12.val*u.a27.val + b.a13.val*u.a37.val + b.a14.val*u.a47.val + b.a15.val*u.a57.val + b.a16.val*u.a67.val))
    (pushDigit (head (q := q) (b.a27.val + u.a27.val + b.a23.val*u.a37.val + b.a24.val*u.a47.val + b.a25.val*u.a57.val + b.a26.val*u.a67.val))
    (pushDigit (head (q := q) (b.a37.val + u.a37.val + b.a34.val*u.a47.val + b.a35.val*u.a57.val + b.a36.val*u.a67.val))
    (pushDigit (head (q := q) (b.a47.val + u.a47.val + b.a45.val*u.a57.val + b.a46.val*u.a67.val))
    (pushDigit (head (q := q) (b.a57.val + u.a57.val + b.a56.val*u.a67.val))
    (pushDigit (head (q := q) (b.a67.val + u.a67.val)) 0))))))))))))))))))))

def endProduct (b u : E q) :=
  pushDigit (head (q := q) (b.a08.val + u.a08.val + b.a01.val*u.a18.val + b.a02.val*u.a28.val + b.a03.val*u.a38.val + b.a04.val*u.a48.val + b.a05.val*u.a58.val + b.a06.val*u.a68.val + b.a07.val*u.a78.val))
    (pushDigit (head (q := q) (b.a18.val + u.a18.val + b.a12.val*u.a28.val + b.a13.val*u.a38.val + b.a14.val*u.a48.val + b.a15.val*u.a58.val + b.a16.val*u.a68.val + b.a17.val*u.a78.val))
    (pushDigit (head (q := q) (b.a28.val + u.a28.val + b.a23.val*u.a38.val + b.a24.val*u.a48.val + b.a25.val*u.a58.val + b.a26.val*u.a68.val + b.a27.val*u.a78.val))
    (pushDigit (head (q := q) (b.a38.val + u.a38.val + b.a34.val*u.a48.val + b.a35.val*u.a58.val + b.a36.val*u.a68.val + b.a37.val*u.a78.val))
    (pushDigit (head (q := q) (b.a48.val + u.a48.val + b.a45.val*u.a58.val + b.a46.val*u.a68.val + b.a47.val*u.a78.val))
    (pushDigit (head (q := q) (b.a58.val + u.a58.val + b.a56.val*u.a68.val + b.a57.val*u.a78.val))
    (pushDigit (head (q := q) (b.a68.val + u.a68.val + b.a67.val*u.a78.val))
    (pushDigit (head (q := q) (b.a78.val + u.a78.val)) 0)))))))

def combine (b u : E q) : E q :=
  ⟨head (q := q) (b.a01.val + u.a01.val),
   head (q := q) (b.a02.val + u.a02.val + b.a01.val*u.a12.val),
   head (q := q) (b.a12.val + u.a12.val),
   head (q := q) (b.a03.val + u.a03.val + b.a01.val*u.a13.val + b.a02.val*u.a23.val),
   head (q := q) (b.a13.val + u.a13.val + b.a12.val*u.a23.val),
   head (q := q) (b.a23.val + u.a23.val),
   head (q := q) (b.a04.val + u.a04.val + b.a01.val*u.a14.val + b.a02.val*u.a24.val + b.a03.val*u.a34.val),
   head (q := q) (b.a14.val + u.a14.val + b.a12.val*u.a24.val + b.a13.val*u.a34.val),
   head (q := q) (b.a24.val + u.a24.val + b.a23.val*u.a34.val),
   head (q := q) (b.a34.val + u.a34.val),
   head (q := q) (b.a05.val + u.a05.val + b.a01.val*u.a15.val + b.a02.val*u.a25.val + b.a03.val*u.a35.val + b.a04.val*u.a45.val),
   head (q := q) (b.a15.val + u.a15.val + b.a12.val*u.a25.val + b.a13.val*u.a35.val + b.a14.val*u.a45.val),
   head (q := q) (b.a25.val + u.a25.val + b.a23.val*u.a35.val + b.a24.val*u.a45.val),
   head (q := q) (b.a35.val + u.a35.val + b.a34.val*u.a45.val),
   head (q := q) (b.a45.val + u.a45.val),
   head (q := q) (b.a06.val + u.a06.val + b.a01.val*u.a16.val + b.a02.val*u.a26.val + b.a03.val*u.a36.val + b.a04.val*u.a46.val + b.a05.val*u.a56.val),
   head (q := q) (b.a16.val + u.a16.val + b.a12.val*u.a26.val + b.a13.val*u.a36.val + b.a14.val*u.a46.val + b.a15.val*u.a56.val),
   head (q := q) (b.a26.val + u.a26.val + b.a23.val*u.a36.val + b.a24.val*u.a46.val + b.a25.val*u.a56.val),
   head (q := q) (b.a36.val + u.a36.val + b.a34.val*u.a46.val + b.a35.val*u.a56.val),
   head (q := q) (b.a46.val + u.a46.val + b.a45.val*u.a56.val),
   head (q := q) (b.a56.val + u.a56.val),
   head (q := q) (b.a07.val + u.a07.val + b.a01.val*u.a17.val + b.a02.val*u.a27.val + b.a03.val*u.a37.val + b.a04.val*u.a47.val + b.a05.val*u.a57.val + b.a06.val*u.a67.val),
   head (q := q) (b.a17.val + u.a17.val + b.a12.val*u.a27.val + b.a13.val*u.a37.val + b.a14.val*u.a47.val + b.a15.val*u.a57.val + b.a16.val*u.a67.val),
   head (q := q) (b.a27.val + u.a27.val + b.a23.val*u.a37.val + b.a24.val*u.a47.val + b.a25.val*u.a57.val + b.a26.val*u.a67.val),
   head (q := q) (b.a37.val + u.a37.val + b.a34.val*u.a47.val + b.a35.val*u.a57.val + b.a36.val*u.a67.val),
   head (q := q) (b.a47.val + u.a47.val + b.a45.val*u.a57.val + b.a46.val*u.a67.val),
   head (q := q) (b.a57.val + u.a57.val + b.a56.val*u.a67.val),
   head (q := q) (b.a67.val + u.a67.val),
   head (q := q) (b.a08.val + u.a08.val + b.a01.val*u.a18.val + b.a02.val*u.a28.val + b.a03.val*u.a38.val + b.a04.val*u.a48.val + b.a05.val*u.a58.val + b.a06.val*u.a68.val + b.a07.val*u.a78.val),
   head (q := q) (b.a18.val + u.a18.val + b.a12.val*u.a28.val + b.a13.val*u.a38.val + b.a14.val*u.a48.val + b.a15.val*u.a58.val + b.a16.val*u.a68.val + b.a17.val*u.a78.val),
   head (q := q) (b.a28.val + u.a28.val + b.a23.val*u.a38.val + b.a24.val*u.a48.val + b.a25.val*u.a58.val + b.a26.val*u.a68.val + b.a27.val*u.a78.val),
   head (q := q) (b.a38.val + u.a38.val + b.a34.val*u.a48.val + b.a35.val*u.a58.val + b.a36.val*u.a68.val + b.a37.val*u.a78.val),
   head (q := q) (b.a48.val + u.a48.val + b.a45.val*u.a58.val + b.a46.val*u.a68.val + b.a47.val*u.a78.val),
   head (q := q) (b.a58.val + u.a58.val + b.a56.val*u.a68.val + b.a57.val*u.a78.val),
   head (q := q) (b.a68.val + u.a68.val + b.a67.val*u.a78.val),
   head (q := q) (b.a78.val + u.a78.val)⟩

def products (q : Nat) : Relay.Arithmetic (E q) :=
  ⟨lineProduct,innerProduct,endProduct,combine⟩

end SizeNine

end UnitriangularModularDiameter.Exact.Frames
