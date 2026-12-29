module

public import BinaryFamilies

/-! # Filtering the two levels of binary lifts by boundary costs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

def bank10 : Families.Rule Guide :=
  ⟨512,cost10,
    fun p => (inverse (lift p 0)).v,
    fun p => (mirror (lift p 0)).v,
    fun p => turn10 (lift p 0),
    fun p => turn10 (mirror (inverse (lift p 0)))⟩

def match10 (ds : Families.Catalog Guide) (f : Key → Bool) (b : W) :=
  let g := (embed (inverse9 b))
  Families.launch ds (turn10 (mirror g) 0)
    (turn10 g) (turn10 (mirror (embed b))) fun x y =>
    f (apply10 x (origin10 y b))


def bank11 : Families.Rule Plan :=
  ⟨1024,cost11,
    fun p => (inverse11 (lift11 p ⟨0,0⟩)).w,
    fun p => (mirror11 (lift11 p ⟨0,0⟩)).w,
    fun p => turn11 (lift11 p ⟨0,0⟩),
    fun p => turn11 (mirror11 (inverse11 (lift11 p ⟨0,0⟩)))⟩

def match11 (ds : Families.Catalog Plan) (f : Wide → Bool) (b : Key) :=
  let g := (above (inverse b) 0)
  Families.launch ds (turn11 (mirror11 g) 0)
    (turn11 g) (turn11 (mirror11 (above b 0))) fun x y =>
    f (apply11 x (origin11 y b))

def act11 (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) :=
  match11 (Families.build bank11 t (splits11 t)) (assess11 a keys b t)

def act10 (a : ByteArray) (f : Key → Bool) (b : Tests) (k d t : Nat) :=
  match10 (Families.build bank10 t (splits10 t)) (assess10 a f b k t d)

@[noinline] def install (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) : Higher :=
  ⟨match11 (Families.build bank11 t (splits11 t)) (assess11 a keys b t)⟩

def prepare10 (a : ByteArray) (f : Key → Bool) (b : Tests) (k m d : Nat) (ts : List Nat) :=
  ts.map fun t => require9 a (k-t) m
    (match10 (Families.build bank10 t (splits10 t)) (assess10 a f b k t d))

def ascend (a : ByteArray) (keys : List Nat) (b : Tests)
    (t u m d layers : Nat) (ts : List Nat) :=
  let f := (install a keys b t).test
  run9 a (66-t-u) layers (prepare10 a f b (65-t) m d ts) &&
    upper10Check a f b (65-t) u d layers

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
