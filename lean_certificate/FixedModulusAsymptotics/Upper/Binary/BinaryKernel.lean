module

public import FixedModulusAsymptotics.Upper.Binary.BinaryWeight
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Sweep

open Binary Finset

namespace Two


open Module

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 2
local notation "M" => (1 : SquareMatrix d 2)


variable {p c j i : Fin (d+1)}

open Track Paths

variable {g : Unitriangular d 2} {r : Fin d} {s : Finset (Fin (d+1))} {k : ℕ}


/-- If the suffix cannot drive a nonzero row signal, that signal
is a linear combination of the prefix equations. -/
theorem dependent (h : ¬Can g p c j i) :
    ∃ u : Data (Ioc p c), ∀ a ∈ Ioo c j,
      (∑ l : Ioc p c, u l * matrix g⁻¹ l a) =
        ∑ l ∈ Ioo c j, matrix g i l * matrix g⁻¹ l a := by
  let T := Ioc p c
  let J := Ioo c j
  let L : ↥T → Form (Data J) := fun t => imageAt g J t
  have hh : ⨅ t, LinearMap.ker (L t) ≤ LinearMap.ker (form g J i J) := by
    intro x hx
    by_contra hn
    apply h
    exact ⟨x,fun a ha => (iInf_le (fun t => LinearMap.ker (L t)) ⟨a,ha⟩ :
      (⨅ t, LinearMap.ker (L t)) ≤ _) hx,hn⟩
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hh)
  refine ⟨u,?_⟩
  intro a ha
  have he (l : I) : imageAt g J l (Pi.single (⟨a,ha⟩:J) 1) = matrix g⁻¹ l a := by
    rw [image_eq,sum_eq_single (⟨a,ha⟩:J)]
    · simp
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    simp
  have hb := congrArg (fun f : Form (Data J) => f (Pi.single ⟨a,ha⟩ 1)) hu
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,L,form_eval,he] at hb
  exact hb

theorem make_row (ht : Tail j.val g) (hi : i ≤ p) (hp : p ≤ c) (_hj : c < j)
    (h : ¬Can g p c j i) :
    ∃ y : Row d, (∀ a, c < a → y a = 0) ∧
      (∀ a ≤ p, through g⁻¹ y a = M i a) ∧ (∀ a ∈ Ioo c j, through g⁻¹ y a = 0) := by
  obtain ⟨u,hu⟩ := dependent h
  let z : Row d := fun a => if a ∈ Ioc c j then matrix g i a else 0
  let w := embed (Ioc p c) u
  refine ⟨matrix g i + w - z,?_,?_,?_⟩
  · intro a ha
    have hw : w a = 0 := embed_out _ (by simp; omega)
    by_cases h' : a ≤ j
    · simp [z,hw,ha,h']
    have hv : matrix g i a = 0 := (congrFun (ht a (by omega)) i).trans
      (Matrix.one_apply_ne (by omega))
    simp [z,hw,hv,h']
  · intro a ha
    have hw : through g⁻¹ w a = 0 :=
      through_zero _ _ _ (fun l hl => embed_out _ (by simp; omega))
    have hz : through g⁻¹ z a = 0 :=
      through_zero _ _ _ (fun l hl => ite_eq_right (by simp; omega))
    rw [map_sub,map_add,through_row,mul_inv_cancel,Pi.sub_apply,Pi.add_apply,hw,hz,
      add_zero,sub_zero]
    rfl
  intro a ha
  have hw : through g⁻¹ w a = through g⁻¹ z a := by
    rw [expansion,hu a ha]
    change _ = ∑ l, z l * matrix g⁻¹ l a
    refine Eq.trans ?_ (sum_subset (subset_univ (Ioo c j)) ?_)
    · exact sum_congr rfl fun l hl => by rw [show z l = matrix g i l from
        ite_eq_left (by simp at hl ⊢; omega)]
    intro l _ hl
    by_cases he : l ∈ Ioc c j
    · rw [matrix_of_lt _ (show a < l by simp at hl he ha; omega),mul_zero]
    rw [show z l = 0 from ite_eq_right he,zero_mul]
  have hm : matrix (1:G) i a = 0 := Matrix.one_apply_ne (by simp at ha; omega)
  rw [map_sub,map_add,through_row,mul_inv_cancel,Pi.sub_apply,Pi.add_apply,hm,zero_add,hw,sub_self]

theorem through_tail (ht : Tail j.val g) (x : Row d) (a : I) (ha : j < a) :
    through g x a = x a := by
  have h : ∀ l, matrix g l a = matrix (1:G) l a := congrFun (ht a ha)
  have he : through g x a = through 1 x a := by
    change ∑ l, x l * matrix g l a = ∑ l, x l * matrix (1:G) l a
    simp only [h]
  rw [he,through_one]


theorem three (hs : 5 ≤ s.card) (f : I → F) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ t ∈ s, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ f a = f b ∧ f b = f t := by
  obtain ⟨U,hU,hc,h⟩ : ∃ U : Finset I, U ⊆ s ∧ 3 ≤ U.card ∧
      ∀ a ∈ U, ∀ b ∈ U, f a = f b := by
    have := card_filter_add_card_filter_not (s := s) (fun a => f a = 0)
    by_cases h : 3 ≤ (s.filter fun a => f a = 0).card
    · exact ⟨_,filter_subset _ _,h,fun _ ha _ hb => (mem_filter.mp ha).2.trans
        (mem_filter.mp hb).2.symm⟩
    refine ⟨s.filter (fun a => ¬f a = 0),filter_subset _ _,by omega,?_⟩
    intro a ha b hb
    exact (show ∀ x y : F, x ≠ 0 → y ≠ 0 → x = y by decide) _ _
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (U.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((U.erase a).erase b).card by
    rw [card_erase_of_mem hb,card_erase_of_mem ha]; omega)
  simp only [mem_erase] at hb ht
  exact ⟨a,hU ha,b,hU hb.2,t,hU ht.2.2,hb.1.symm,ht.2.1.symm,ht.1.symm,h a ha b hb.2,
    h b hb.2 t ht.2.2⟩

/-- A usable prefix row. The row and its coefficient vector both
end at the cut, and a pivot remains in the active head. -/
def Good (g : G) (s : Finset I) (p c : I) (y : Row d) :=
  (∀ a, c < a → y a = 0) ∧ (∀ a, c < a → through g⁻¹ y a = 0) ∧
    (∀ a ≤ p, a ∉ s → through g⁻¹ y a = 0) ∧ ∃ a ∈ s, through g⁻¹ y a ≠ 0

theorem good_rows (ht : Tail j.val g) (hp : p ≤ c) (hj : c < j)
    (hs : 5 ≤ s.card) (hsp : ∀ i ∈ s, i ≤ p) (h : ∀ i ∈ s, ¬Can g p c j i) :
    ∃ x y, Good g s p c x ∧ Good g s p c y ∧ Good g s p c (x+y) := by
  have aux (i : I) : ∃ y : Row d, i ∈ s →
      (∀ a, c < a → y a = 0) ∧ (∀ a ≤ p, through g⁻¹ y a = M i a) ∧
      (∀ a ∈ Ioo c j, through g⁻¹ y a = 0) := by
    by_cases hi : i ∈ s
    · obtain ⟨y,hh⟩ := make_row ht (hsp i hi) hp hj (h i hi)
      exact ⟨_,fun _ => hh⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose Y hy using aux
  have pair (a b : I) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
      (he : through g⁻¹ (Y a) j = through g⁻¹ (Y b) j) : Good g s p c (Y a+Y b) := by
    obtain ⟨h0,h1,h2⟩ := hy a ha
    obtain ⟨k0,k1,k2⟩ := hy b hb
    have hz (t : I) (ht' : c < t) : (Y a + Y b) t = 0 := by simp [h0 t ht',k0 t ht']
    refine ⟨hz,?_,?_,a,ha,?_⟩
    · intro t hct
      rcases lt_trichotomy t j with h'|rfl|h'
      · have ht' := mem_Ioo.mpr ⟨hct,h'⟩
        rw [map_add,Pi.add_apply,h2 _ ht',k2 _ ht',zero_add]
      · rw [map_add,Pi.add_apply,he]; exact (show ∀ z : F, z+z = 0 by decide) _
      rw [through_tail ht.inv _ _ h',hz _ hct]
    · intro t ht' htn
      rw [map_add,Pi.add_apply,h1 t ht',k1 t ht',
        Matrix.one_apply_ne (show a ≠ t by rintro rfl; contradiction),
        Matrix.one_apply_ne (show b ≠ t by rintro rfl; contradiction),zero_add]
    rw [map_add,Pi.add_apply,h1 a (hsp _ ha),k1 a (hsp _ ha),
      Matrix.one_apply_eq,Matrix.one_apply_ne hne.symm,add_zero]
    exact one_ne_zero
  obtain ⟨a,ha,b,hb,t,ht',hab,hat,hbt,h1,h2⟩ := three hs (fun a => through g⁻¹ (Y a) j)
  refine ⟨_,_,pair _ _ ha hb hab h1,pair _ _ hb ht' hbt h2,?_⟩
  rw [add_assoc,← add_assoc (Y b),show Y b+Y b = 0 by
    funext l; exact (show ∀ z : F, z+z = 0 by decide) _,zero_add]
  exact pair _ _ ha ht' hat (h1.trans h2)



theorem Good.shift {y : Row d} (h : Good g s p c y) (ht : Tail j.val g)
    (hsp : ∀ i ∈ s, i ≤ p) {x : Data (Ioc p c)} (hx : x ∈ shifts g p c j) :
    Good g s p c (y+embed _ x) := by
  obtain ⟨h0,h1,h2,i,hi,h3⟩ := h
  have he (a : I) (ha : a ≤ p) : through g⁻¹ (y+embed _ x) a = through g⁻¹ y a := by
    rw [map_add,Pi.add_apply,through_zero _ (embed _ x) a
      (fun l hl => embed_out _ (by simp; omega)),add_zero]
  have hw (a : I) (ha : c < a) : (y+embed _ x) a = 0 := by
    rw [Pi.add_apply,h0 _ ha,embed_out _ (by simp; omega),zero_add]
  refine ⟨hw,?_,fun a ha h' => (he a ha).trans (h2 _ ha h'),i,hi,by rw [he i (hsp i hi)]; exact h3⟩
  intro l hl
  by_cases hj : l ≤ j
  · rw [map_add,Pi.add_apply,h1 l hl,shifts_zero hx _ (mem_Ioc.mpr ⟨hl,hj⟩),zero_add]
  rw [through_tail ht.inv _ _ (lt_of_not_ge hj),hw _ hl]

theorem heavy (ht : Tail j.val g) (hp : p ≤ c) (hj : c < j)
    (hs : 5 ≤ s.card) (hsp : ∀ i ∈ s, i ≤ p) (h : ∀ i ∈ s, ¬Can g p c j i) :
    ∃ y, Good g s p c y ∧
      4*(c.val-p.val) ≤ 3*(amount (Ioc p c) y + amount (Ioc p c) (through g⁻¹ y)) +
        4*(cross g (Ioc p c) (Ioo c j)).rank + 4 := by
  obtain ⟨a,b,ha,hb,hab⟩ := good_rows ht hp hj hs hsp h
  let K := shifts g p c j
  let T := Ioc p c
  obtain ⟨u,hu,hu'⟩ := boost 1 K a
  obtain ⟨v,hv,hv'⟩ := boost g⁻¹ K b
  rw [through_one] at hu'
  let x := a + embed T u
  let y := b + embed T v
  have hx : Good g s p c x := ha.shift ht hsp hu
  have hy : Good g s p c y := hb.shift ht hsp hv
  have hz : Good g s p c (x+y) := by
    unfold x y
    rw [add_add_add_comm,← map_add]
    exact hab.shift ht hsp (K.add_mem hu hv)
  have he := (triple_weight T x y).1
  have hf := (triple_weight T (through g⁻¹ x) (through g⁻¹ y)).2
  rw [← map_add] at hf
  by_contra! h'
  have := h' _ hx
  have := h' _ hy
  have := h' _ hz
  have hk : c.val-p.val ≤ (cross g T (Ioo c j)).rank + finrank F K + 1 := shifts_size g p c j
  change finrank F K ≤ amount T x at hu'
  change finrank F K ≤ amount T (through g⁻¹ y) at hv'
  unfold T at he hf hk hu' hv'
  omega

theorem Good.pivot {y : Row d} (h : Good g s p c y) (hsp : ∀ i ∈ s, i ≤ p) :
    ∃ i ∈ s, through g⁻¹ y i = 1 ∧ ∀ a < i, through g⁻¹ y a = 0 := by
  let U := s.filter (fun a => through g⁻¹ y a ≠ 0)
  have hn : U.Nonempty := Finset.filter_nonempty_iff.mpr h.2.2.2
  let i := U.min' hn
  obtain ⟨hi,hz⟩ := mem_filter.mp (show i ∈ U from min'_mem _ _)
  refine ⟨_,hi,(show ∀ z : F, z ≠ 0 → z = 1 by decide) _ hz,?_⟩
  intro a ha
  by_cases he : a ∈ s
  · by_contra hh
    exact ha.not_ge (min'_le _ _ (mem_filter.mpr ⟨he,hh⟩))
  exact h.2.2.1 a (ha.trans_le (hsp _ hi)).le he


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
