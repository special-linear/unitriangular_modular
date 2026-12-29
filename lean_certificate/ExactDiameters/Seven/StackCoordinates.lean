module

public import StackSeven
public import ExactDiameters.Frames.Models.FrameSevenModel
public import ExactDiameters.Frames.Reduction.FrameGroups
public import ExactDiameters.Six.Residues.DeepCuts

/-! # Soundness of the second column lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {q t cap budget radius : ℕ} {ps : Table q} {g y : E q} {b : FoldedSix.E q}
    {accept : E q → Bool}

theorem endCol_eq (v u : E q) : endCol v u = col (mul v u) := by
  simp only [endCol,col,mul,pushDigit,head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod,Nat.mod_add_mod]

theorem embed_zero (b : FoldedSix.E q) : col (embed b) = 0 := by rfl

theorem embed_eta (h : col g = 0) : embed (leadingSix g) = g := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := zero_col h
  cases g
  simp_all only [embed,leadingSix]

theorem leading_eq (g : E q) : leading (decode g) = FoldedSix.decode (leadingSix g) := by
  apply FoldedSix.pack_injective
  rw [FoldedSix.pack_decode]
  rfl

theorem leading_le (h : col g = 0) : (model q).len g ≤ FoldedSix.len (leadingSix g) := by
  have hc : lastColumn (Word.eval ([] : Word 6) (q+1)) = lastColumn (decode g) := by
    apply col_eq.mp
    rw [pack_decode,h]
    rfl
  have hl := length_le_strip hc
  change wordLength (decode g) ≤ wordLength (FoldedSix.decode (leadingSix g))
  simpa only [residualBlock,show Word.eval ([] : Word 6) (q+1) = 1 from rfl,inv_one,
    one_mul,leading_eq,List.length_nil,zero_add] using hl

theorem residual_sound (he : mul (get ps (col y)).build (inv (embed b)) = y)
    (hy : Minimal (ops q) ps y) (hn : normal q (col y) = col y)
    (ht : (get ps (col y)).word.length = t)
    (h : residual ps (directory ps t) accept b = true) : accept y = true := by
  let p := get ps (col y)
  have hi : inv y = mul (embed b) (inv p.build) :=
    (model q).inv_product (b := embed b) (p := p) he
  have hr : col (mirror (mul (join q 0 (row (embed b))) (inv p.build))) =
      col (mirror (inv y)) := by
    rw [hi]
    exact (model q).inverse_row (b := embed b) (embed_zero b) _
  have hx : entry ps (col y) ∈ atV (directory ps t) (row (embed b)) := by
    rw [directory,atV_ofFn _ (row_lt _),List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨col y, ?_,rfl⟩,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (col_lt y),
        Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr hn,beq_iff_eq.mpr ht⟩⟩
    · change decide (p.score ≤ (get ps (col (mirror (mul (join q 0 (row (embed b)))
        (inv p.build))))).score) = true
      rw [hr]
      exact decide_eq_true hy.2.2
  have hu := List.all_eq_true.mp h _ hx
  change (decide ((get ps (endCol (embed b) (inv p.build))).score < p.score) ||
    (decide ((get ps (col (mirror (mul p.build (inv (embed b)))))).score < p.score) ||
      accept (mul p.build (inv (embed b))))) = true at hu
  change mul p.build (inv (embed b)) = y at he
  rw [endCol_eq, ← hi, he,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    decide_eq_true_eq] at hu
  exact (hu.resolve_left (Nat.not_lt.mpr hy.1)).resolve_left (Nat.not_lt.mpr hy.2.1)

theorem split (hp : ps = plans (ops q) radius)
    (hv : all (good (ops q) ps radius) (count 5 q) = true) (y : E q) :
    let p := get ps (col y)
    p.word.length ≤ radius ∧ ∃ b : FoldedSix.E q,
      mul p.build (inv (embed b)) = y ∧
      (model q).len y ≤ p.word.length + FoldedSix.len b := by
  let p := get ps (col y)
  obtain ⟨hc,ht,_⟩ := good_spec (all_spec hv _ (col_lt y))
  obtain ⟨r,hr,her⟩ := (model q).enc.split_off_column p.build y hc
  let z := inv r
  have hz : col z = 0 := (model q).inv_zero (b := r) hr
  have hi : inv z = r := (model q).inv_twice _
  refine ⟨ht,leadingSix z,?_,?_⟩
  · rw [embed_eta hz,hi]
    exact her
  · have hl : (model q).len y ≤ (model q).len p.build + (model q).len r := by
      rw [← her]
      exact (model q).enc.len_mul _ _
    have hz' : (model q).len z = (model q).len r := (model q).len_inv _
    refine hl.trans (Nat.add_le_add ((model q).plan_cost hp _).1 ?_)
    rw [← hz']
    exact leading_le hz

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
