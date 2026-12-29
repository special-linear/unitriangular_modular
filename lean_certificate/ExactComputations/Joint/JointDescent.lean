module

public import FrameCenter

/-! # Finding words which clear two boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

/- The state is a column v, the first row s of the inverse written in
reverse order, and the corner a. Simultaneous negation at a middle
coordinate identifies search vertices. Only the resulting words are
used in length bounds. Their effects are checked by multiplication. -/

variable {k q : Nat} {E F : Type}

structure Point where
  v : Nat
  s : Nat
  a : Nat
  deriving Inhabited

structure Alphabet where
  size : Nat
  code : Array Nat
  repr : Array Nat

def alphabet (m : Nat) (fold : Bool) : Alphabet := Id.run do
  let mut code := #[]
  let mut repr := #[]
  for i in [0:m*m] do
    let j := ((m-i%m)%m) + m * ((m-i/m)%m)
    if fold && j < i then
      code := code.push code[j]!
    else
      code := code.push repr.size
      repr := repr.push i
  return ⟨repr.size,code,repr⟩

/-- Tables for the first letter, two adjacent coordinates and the last
letter. Each table carries both directions of the letter. -/
structure Rule where
  scale : Nat
  size : Nat
  plus : Array Nat
  minus : Array Nat
  deriving Inhabited

def rules (d m : Nat) (c : Alphabet) : Array Rule := Id.run do
  let n := c.size
  let encode := fun v s => c.code[v%m + m*(s%m)]!
  let start (e i : Nat) :=
    let x := c.repr[i/m]!
    (i%m+e*(x%m))%m + m*encode x (x/m+(m-e))
  let inner (e i : Nat) :=
    let x := c.repr[i%n]!
    let y := c.repr[i/n]!
    encode (x+e*(y%m)) (x/m) + n*encode y (y/m+(m-e)*(x/m))
  let last (e i : Nat) :=
    let x := c.repr[i]!
    encode (x+e) (x/m)
  let tab (f : Nat → Nat → Nat) (scale size : Nat) :=
    Rule.mk scale size (Array.ofFn (n := size) fun i => f 1 i.val)
      (Array.ofFn (n := size) fun i => f (m-1) i.val)
  let mut result := #[tab start 1 (m*n)]
  let mut p := m
  for _ in [1:d] do
    result := result.push (tab inner p (n*n))
    p := p*n
  return result.push (tab last p n)

@[inline] def advance (r : Rule) (x : Nat) (minus : Bool) : Nat :=
  let v := (x/r.scale)%r.size
  let y := if minus then r.minus[v]! else r.plus[v]!
  (x-r.scale*v)+r.scale*y

def distances (d m fuel : Nat) (c : Alphabet) := Id.run do
  let n := m*c.size^d
  let rs := rules d m c
  let mut a := (emptyBytes n).set! 0 1
  for i in [1:fuel+1] do
    let l := i.toUInt8
    let h := (i+1).toUInt8
    for j in [0:n] do
      if a[j]! == l then
        for r in rs do
          a := Frames.visit a (advance r j false) h
          a := Frames.visit a (advance r j true) h
  return a

def label (d m : Nat) (c : Alphabet) (p : Point) := Id.run do
  let mut t := 0
  for i in [0:d] do
    let v := (p.v / m^(d-1-i)) % m
    let s := (p.s / m^i) % m
    t := c.size*t+c.code[v+m*s]!
  return m*t+p.a

def normalize (d m : Nat) (c : Alphabet) (x : Nat) := Id.run do
  let mut t := x % m
  let mut b := m
  let mut w := x/m
  for _ in [0:d] do
    t := t+b*c.code[w%(m*m)]!
    b := b*c.size
    w := w/(m*m)
  return t

structure Search where
  c : Alphabet
  raw : Alphabet
  row : Array Rule
  depth : ByteArray
  fuel : Nat

def prepare (d m fuel : Nat) : Search :=
  let c := alphabet m true
  let r := alphabet m false
  ⟨c,r,rules d m r,distances d m fuel c,fuel⟩

def downhill (k m : Nat) (h : Search) (x : Nat) (j : Step (k+1)) :=
  let y := advance h.row[j.1.val]! x j.2
  (j,y,h.depth[normalize (k+1) m h.c y]!)

def walk (k m : Nat) (h : Search) (x seed : Nat) : Nat → Path (k+1)
  | 0 => []
  | n+1 =>
    if x == 0 then [] else
    let v := h.depth[normalize (k+1) m h.c x]!
    let opts := ((steps (k+1)).map (downhill k m h x)).filter fun p => p.2.2 < v
    if opts.isEmpty then [] else
      let i := if seed == 0 then 0 else if seed == 1 then opts.length-1 else seed%opts.length
      let p := opts[i]!
      let nxt := if seed < 2 then seed else 2+(seed*48271+17)%2147483629
      p.1 :: walk k m h p.2.1 nxt n

def trail (k m : Nat) (h : Search) (p : Point) (i : Nat) :=
  let seed := if i < 2 then i else i*101119+1477
  walk k m h (label (k+1) m h.raw p) seed h.fuel

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
