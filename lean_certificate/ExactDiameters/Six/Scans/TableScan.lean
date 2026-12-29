module

public import ExactDiameters.Six.Scans.TableRows
public import ExactDiameters.Six.Scans.TableInverse

/-! # Unpacking the data used by a column scan -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables

set_option autoImplicit false

open Sieve Direct

set_option maxHeartbeats 320000

variable {q target t radius split undo cap parts j : Nat} {ps : Plans q} {c : Chart}
    {a : ByteArray} {ks : Directory} {down : Vector Mask (blocks q)}
    {keys : List Nat} {ts : List (Nat × Nat)}

private theorem compressed_all (ys : List Nat) (rad : ByteArray)
    (f : Data q → Bool) (g : Selectors q → Bool)
    (same : ∀ z s, Faithful z s → f z = g s)
    (h : (ys.map fun i => shrink (prepare ps rad i)).all Prod.fst = true) :
    ((ys.map fun i => shrink (prepare ps rad i)).map Prod.snd).all f =
      ((ys.map (build ps rad)).map Prod.snd).all g := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at h
    simp only [List.map_cons,List.all_cons,ih h.2]
    rw [same _ _ (shrink_spec h.1).2]
    rfl

private theorem eliminate_vacant {add : Adds} {rows : Vector Nat (width q)} {js : List Chunk}
    {middle back : E q} {xs : List (Data q)} {flag : Bool} :
    (xs.all (vacant middle down) ||
      (flag || xs.all (sift ps c a ks target t add rows js middle back down))) =
    (flag || xs.all (sift ps c a ks target t add rows js middle back down)) := by
  cases h : xs.all (vacant middle down) with
  | false => rfl
  | true =>
    have ok : xs.all (sift ps c a ks target t add rows js middle back down) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      have hv := List.all_eq_true.mp h x hx
      simp only [vacant] at hv
      simp only [sift,hv,Bool.true_or]
    rw [ok,Bool.or_true,Bool.true_or]

theorem inspect_eq (ys : List Nat) (rad : ByteArray)
    (ok : Vector Bool c.reps.size)
    (h : (ys.map fun i => shrink (prepare ps rad i)).all Prod.fst = true) (i : Nat) :
    inspect ps c a ks target t (adds q) ((ys.map fun j => shrink (prepare ps rad j)).map Prod.snd)
      ok down i =
    Packed.inspect ps c a ks target t (adds q) ((ys.map (build ps rad)).map Prod.snd) ok down i := by
  let js := Packed.active q c a target t i
  let rows := Vector.ofFn (n := width q) fun r => inverseRow q i r.val
  let b := join q i 0
  have he := compressed_all (ps := ps) ys rad
    (sift ps c a ks target t (adds q) rows js b (inv b) down)
    (Packed.sift ps c a ks target t (adds q) rows js b (inv b) down)
    (fun _ _ hf => hf.sift_eq _ _ _ _ _ _ _ _ _ _ _ _) h
  simp only [inspect,Packed.inspect,inverseRows_eq,eliminate_vacant]
  rw [he]

private theorem build_first (ps : Plans q) (rad : ByteArray) (i : Nat) :
    (build ps rad i).1 = ready (prepare ps rad i) := by simp only [build]

private theorem compressed_ready (ys : List Nat) (rad : ByteArray)
    (h : (ys.map fun i => shrink (prepare ps rad i)).all Prod.fst = true) :
    (ys.map (build ps rad)).all Prod.fst = true := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at h ⊢
    rw [build_first]
    exact ⟨(shrink_spec (x := prepare ps rad i) h.1).1,ih h.2⟩

theorem portion_sound
    (h : portion ps c a ks down target radius split t parts j = true) :
    Packed.portion ps c a ks down target radius split t parts j = true := by
  let ys := (candidates ps t).filter fun v => v % parts == j
  let rad := radii q radius
  simp only [portion,Bool.and_eq_true] at h
  simp only [Packed.portion,Bool.and_eq_true]
  constructor
  · exact compressed_ready (ps := ps) ys rad h.1
  have he := funext (inspect_eq (ps := ps) (c := c) (a := a) (ks := ks)
    (target := target) (t := t) (down := down) ys rad (Packed.possible c a (target-t)) h.1)
  exact (congrArg (fun f : Nat → Bool =>
    Slices.all (fun i => f (permute q i)) 0 (blocks q) split) he).symm.trans h.2

private theorem every_mono {p r : Nat → Bool} (hr : ∀ i, p i = true → r i = true)
    {n : Nat} (h : every p n = true) : every r n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h ⊢
    exact ⟨hr _ h.1,ih h.2⟩

theorem batch_sound {b : Nat × Nat} (h : batch ps c a ks down target radius split b = true) :
    Packed.batch ps c a ks down target radius split b = true := by
  rw [batch,Bool.and_eq_true] at h
  rw [Packed.batch,Bool.and_eq_true]
  exact ⟨h.1,every_mono (fun _ hv => portion_sound hv) h.2⟩

theorem verify_sound (h : verify q target radius split undo keys ts c a = true) :
    Packed.verify q target radius split undo keys ts c a = true := by
  rw [verify,Bool.and_eq_true] at h
  rw [Packed.verify,Bool.and_eq_true]
  exact ⟨h.1,List.all_eq_true.mpr fun b hb => batch_sound (List.all_eq_true.mp h.2 b hb)⟩

theorem check_sound (h : check q cap target radius split undo keys ts = true) :
    Thin.check q cap target radius split undo keys ts = true := by
  simp only [check] at h
  simp only [Thin.check]
  generalize Thin.generate q (chart q) = tables at h ⊢
  obtain ⟨z,f⟩ := tables
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1,
    verify_sound (Bool.and_eq_true_iff.mp h).2⟩

end UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables
