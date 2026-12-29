module

public import SixDirect

/-! # Testing a further column after the size-six reductions

The continuation is applied only to points that survive the cheaper
length tests. The final traversal checks every sign and orientation
of the residual that can be needed in the next dimension. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Relay

set_option autoImplicit false

open Sieve Direct

variable {q : Nat}

def finish (ps : Plans q) (c : Chart) (a : ByteArray) (nextStage : E q → Bool)
    (target : Nat) (g : E q) :=
  close ps c a (target-1) g || nextStage g

@[inline] def rowOK (ps : Plans q) (c : Chart) (a : ByteArray) (nextStage : E q → Bool)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Selectors q) (b : FixedBlock q) (r : Nat) : Bool :=
  cheap c a x.a b.first (target-t) r ||
    (let v := sumRow q add b.direction (atN rows r)
     !atN x.forward v || cheap c a x.b b.second (target-t) r ||
       finish ps c a nextStage target (assemble x.p.build back v))

def walk (ps : Plans q) (c : Chart) (a : ByteArray) (nextStage : E q → Bool)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Selectors q) (b : FixedBlock q) (start : Nat) : Nat → Mask → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 ||
    (let i := select z
     rowOK ps c a nextStage target t add rows back x b (start+i) &&
       walk ps c a nextStage target t add rows back x b start n (z &&& ~~~((1 : Mask) <<< i.toUInt64)))

def sift (ps : Plans q) (c : Chart) (a : ByteArray) (nextStage : E q → Bool)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (js : List Chunk)
    (middle back : E q) (down : Vector Mask (blocks q)) (x : Selectors q) : Bool :=
  let g := atN x.gates (lastOf middle x.backwards)
  g.allowed == 0 || (x.sym &&& atN down (coreOf middle x.backwards)) != 0 ||
    (let b : FixedBlock q := ⟨rowOf x.p.build back, g.rows,
       address c (coreOf middle x.a.delta), address c (coreOf middle x.b.delta)⟩
     js.all fun j =>
       let z := j.bits &&& atN b.rows (j.start/64)
       z == 0 || walk ps c a nextStage target t add rows back x b j.start 64 z)

def inspect (ps : Plans q) (c : Chart) (a : ByteArray) (nextStage : E q → Bool)
    (target t : Nat) (add : Adds) (xs : List (Selectors q))
    (activeBlock : Vector Bool c.reps.size) (down : Vector Mask (blocks q)) (h : Nat) : Bool :=
  !(atN activeBlock (address c h).id) ||
    (let js := active q c a target t h
     js.isEmpty ||
       (let rows := Vector.ofFn (n := width q) fun r => inverseRow q h r.val
        let b := join q h 0
        xs.all (sift ps c a nextStage target t add rows js b (inv b) down)))


def portion (ps : Plans q) (c : Chart) (a : ByteArray) (nextStage : E q → Bool)
    (down : Vector Mask (blocks q)) (target radius split t : Nat) : Bool :=
  let rad := radii q radius
  let xs := (candidates ps t).map (build ps rad)
  xs.all Prod.fst &&
    (let f := inspect ps c a nextStage target t (adds q) (xs.map Prod.snd) (possible c a (target-t)) down
     Slices.all (fun i => f (permute q i)) 0 (blocks q) split)


def passed (ps : Plans q) (c : Chart) (a : ByteArray) (target radius split : Nat)
    (nextStage : E q → Bool) (ts : List Nat) : Bool :=
  let down := Vector.ofFn (n := blocks q) fun h => movesDown q h.val
  ts.all (portion ps c a nextStage down target radius split)

def restore (nextStage : E q → Bool) (g : E q) :=
  (List.range 32).all fun s =>
    let b := flip s g
    nextStage b && nextStage (mirror b) &&
      let c := inv b
      nextStage c && nextStage (mirror c)

def code (b : E q) : Nat :=
  pushDigit b.a01 (pushDigit b.a02 (pushDigit b.a12 (pushDigit b.a03 (pushDigit b.a13 (pushDigit b.a23 (pushDigit b.a04 (pushDigit b.a14 (pushDigit b.a24 (pushDigit b.a34 (pushDigit b.a05 (pushDigit b.a15 (pushDigit b.a25 (pushDigit b.a35 (pushDigit b.a45 (0)))))))))))))))

end UnitriangularModularDiameter.Exact.FoldedSix.Relay
