module

public import WordFrames
public import JointDistributed

/-! # Specialized boundary checks in size eight modulo five -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace Quinary

abbrev Core := SizeSeven.E 4
abbrev Full := SizeEight.E 4
abbrev Bank := Directory (Actions 5 Core)

/-- A cut only needs the row and middle coordinates of the product. -/
@[noinline] def dropsAt (c : @& Chart) (a : @& ByteArray) (ls : @& List (Cut 5 Core))
    (b : @& Core) : Bool :=
  ls.any fun l =>
    let h := SizeSeven.wordBlock l.clear b
    let j := SizeSeven.wordRow l.clear b
    decide (l.cost + dist a (index c h j) < 39)

/-- The residual matrices and the catalog are shared by all corner tests. -/
@[noinline] def cornerAt (c : @& Chart) (a : @& ByteArray) (accept : @& (Full → Bool))
    (d : @& Bank) (b h : @& Core) (x y : @& Pair) (i : Nat) : Bool :=
  let l := d.data[x.source]![y.source]![i]!
  !l.viable ||
    (let g := d.data[x.opposite]![y.opposite]![l.turn]!
     !g.viable ||
       (if l.cost ≤ g.cost then dropsAt c a l.cuts b || dropsAt c a g.cuts h
        else dropsAt c a g.cuts h || dropsAt c a l.cuts b) ||
       accept (SizeEight.quinaryOps.mul
         ((coordsEight 4).build ⟨d.keys[x.source]!,d.keys[y.source]!,i⟩)
         ((SizeEight.interior 4).frame 0 b)))

@[inline] def imagesOf (d : Bank) (b : Core) (l : List (Probe Core)) : List Pair :=
  l.foldl (fun pairs x =>
    let j := d.lookup[SizeSeven.wordCol b x.neg]!
    if j < d.keys.size then ⟨d.lookup[x.key]!,j⟩ :: pairs else pairs) []

/-- Up to sign the corner has three values. Evaluating these directly
avoids constructing a new function for each pair of boundary vectors. -/
@[inline] def three (p : Nat → Bool) := p 2 && (p 1 && (p 0 && true))

variable (c : Chart) (a : ByteArray) (accept : Full → Bool)
    (d : Bank) (lv ls : List (Probe Core))

def pairsAt (b h : Core) :=
  let xs := imagesOf d h lv
  let ys := imagesOf d ((coordsEight 4).reflect b) ls
  xs.all fun x => ys.all fun y => three (cornerAt c a accept d b h x y)

def examineAt (i : Nat) (b : Core) :=
  decide (order SizeSeven.quinaryOps c ((coordsEight 4).reflect b) < i) ||
    (let h := SizeSeven.quinaryOps.inv b
     decide (order SizeSeven.quinaryOps c h < i) ||
       decide (order SizeSeven.quinaryOps c ((coordsEight 4).reflect h) < i) ||
       pairsAt c a accept d lv ls b h)

def sliceAt (i : Nat) :=
  let root := c.reps[i]!
  all (fun j => examineAt c a accept d lv ls i
    (SizeSeven.quinaryOps.join root c.rows[j]!)) c.rows.size

def run (ps : Plans 6 4 Full) (h : Search) (t n : Nat) :=
  let l := vectors ps t
  let bank := catalog SizeSeven.quinaryOps SizeEight.quinaryOps (SizeEight.interior 4)
    (coordsEight 4) ps t h n
  let vs := probes (coordsEight 4) (l.filter (prefer SizeSeven.quinaryOps (coordsEight 4)))
  let ss := probes (coordsEight 4) l
  scatter (sliceAt c a accept bank vs ss) c.reps.size

theorem slice_eq :
    sliceAt c a accept d lv ls =
      slice SizeSeven.quinaryOps SizeEight.quinaryOps (SizeEight.interior 4)
        SizeSeven.quinaryProducts (coordsEight 4) c a 39 accept d lv ls := by
  rfl

theorem run_eq (ps : Plans 6 4 Full) (h : Search) (t n : Nat) :
    run c a accept ps h t n =
      distributed SizeSeven.quinaryOps SizeEight.quinaryOps (SizeEight.interior 4)
        SizeSeven.quinaryProducts (coordsEight 4) c a 39 accept ps h t n := by
  simp only [run,slice_eq,distributed]

end Quinary

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
