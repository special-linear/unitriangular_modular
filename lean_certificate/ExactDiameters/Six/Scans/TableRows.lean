module

public import SixTables
public import ExactDiameters.Six.Scans.SieveCache

/-! # Certification of the shared row references -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables

set_option autoImplicit false

open Sieve Direct

variable {q i : Nat} {s : Selectors q} {x : Choice q} {z : Data q}

structure Faithful (z : Data q) (s : Selectors q) : Prop where
  plan : z.p = s.p
  back : z.backwards = s.backwards
  signs : z.sym = s.sym
  firstDelta : z.da = s.a.delta
  secondDelta : z.db = s.b.delta
  gate : ∀ i, rowGate z i = atN s.gates i
  allow : ∀ i, accepts z i = atN s.forward i
  a : ∀ i, rowA z i = atN s.a.effect i
  b : ∀ i, rowB z i = atN s.b.effect i

private theorem outside {n : Nat} {α : Type} [Inhabited α] (v : Vector α n)
    (hi : ¬ i < n) : atN v i = default := by
  rw [atN,getElem!_neg _ _ (by simpa using hi)]

theorem verified_faithful {l : Array Mask} {ds : Codes q}
    (h : verified x l ds = true) :
    Faithful (compress x l ds) (compile x) := by
  have he (j : Nat) (hj : j < width q) := every_spec h j hj
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j < width q
    · have hp := he j hj
      change ((if j < width q then
        (l.map (fun v => Gate.mk v (maskRows x (firstMasks x) v)))[reference (atN ds j)]!
        else default)) = atN (cache x) j
      rw [ite_eq_left hj,cache_eq x hj,getElem!_pos _ _ (by simpa using hp.1.2),Array.getElem_map]
      have ht := hp.2
      rw [getElem!_pos l _ hp.1.2] at ht
      rw [ht]
    rw [rowGate,ite_eq_right hj,outside _ hj]
  · intro j
    change permits (atN ds j) = atN x.forward j
    by_cases hj : j < width q
    · exact (he j hj).1.1.2
    rw [outside _ hj,outside _ hj]
    rfl
  · intro j
    change first (atN ds j) = atN x.alt1.effect j
    by_cases hj : j < width q
    · exact (he j hj).1.1.1.1
    rw [outside _ hj,outside _ hj]
    rfl
  · intro j
    change second (atN ds j) = atN x.alt2.effect j
    by_cases hj : j < width q
    · exact (he j hj).1.1.1.2
    rw [outside _ hj,outside _ hj]
    rfl

theorem shrink_spec (h : (shrink x).1 = true) :
    ready x = true ∧ Faithful (shrink x).2 (compile x) :=
  ⟨(Bool.and_eq_true_iff.mp h).1,verified_faithful (Bool.and_eq_true_iff.mp h).2⟩

variable (ps : Plans q) (c : Chart) (a : ByteArray) (ks : Directory)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (b : FixedBlock q) (start n : Nat)

theorem Faithful.row_eq (h : Faithful z s) (i : Nat) :
    rowOK ps c a ks target t add rows back z b i =
    Packed.rowOK ps c a ks target t add rows back s b i := by
  simp only [rowOK,Packed.rowOK,Packed.cheap,h.a,h.b,h.allow,h.plan]

theorem Faithful.walk_eq (h : Faithful z s) (r : Mask) :
    walk ps c a ks target t add rows back z b start n r =
    Packed.walk ps c a ks target t add rows back s b start n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [walk,Packed.walk]
    dsimp only
    rw [h.row_eq,ih]

theorem Faithful.sift_eq (h : Faithful z s) (js : List Chunk)
    (middle : E q) (down : Vector Mask (blocks q)) :
    sift ps c a ks target t add rows js middle back down z =
    Packed.sift ps c a ks target t add rows js middle back down s := by
  simp only [sift,Packed.sift,h.gate,h.plan,h.back,h.signs,h.firstDelta,h.secondDelta,h.walk_eq]

end UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables
