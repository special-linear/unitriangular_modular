module

public import FixedModulusAsymptotics.Upper.Binary.BinaryKernel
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


theorem left_word (x : Row d) (hi : i < r.castSucc) (hk : r.val+2 ≤ i.val+k)
    (hj : r.succ < j) (h0 : ∀ a < i, x a = 0) (h1 : x i = 1)
    (hz : ∀ a, j < a → x a = 0) {n : ℕ} (hw : Chain 2 1 [1] (seg r.succ j x) n) :
    ∃ V : G, Cost V (n+4+2*(k*budget 2 k)) ∧ Tail j.val V ∧ matrix V i = x ∧
      ∀ a, a < r.castSucc → a ≠ i → matrix V a = M a := by
  have hr0 : r.castSucc.val = r.val := rfl
  obtain ⟨P,_,_,hp,_⟩ := adjust 1 r.castSucc x (Ioi r.castSucc) d d
    (by intro a ha; exact ⟨mem_Ioi.mp ha,by omega,by omega⟩)
  rw [one_mul] at hp
  have hr : r.val < j.val := by simp [Fin.lt_def] at hj; omega
  have hq : j.val ≤ d := by omega
  have he : seg r.succ j x = List.ofFn (fun l : Fin (j.val-r.val-1) =>
      matrix P r.castSucc ⟨r.val+2+l.val,by omega⟩) := by
    rw [seg_end _ _ hj]
    change rowList r.succ j x 0 = _
    rw [rowList_eq r j 0 (by decide) hj]
    congr 1
    funext l
    rw [hp,ite_eq_left (by simp [Fin.lt_def]; omega)]
  rw [he] at hw
  obtain ⟨V,hv,hf,hvt,hrow⟩ := Chain.interval r P hr hq isUnit_one hw
  obtain ⟨A,ha,hat,hA,hA'⟩ := Sweep.combine V i (fun _ => 1) {r.castSucc} k j.val (by
    intro l hl
    obtain rfl := mem_singleton.mp hl
    exact ⟨hi,by simp; omega,by simp; omega⟩)
  have he' (l : I) (hl : r.castSucc < l) : matrix (A*V) i l = x l := by
    rw [hA,hf _ hi,Matrix.one_apply_ne (hi.trans hl).ne,zero_add,sum_singleton,one_mul]
    by_cases h : l.val ≤ j.val
    · rw [hrow l h,hp,ite_eq_left (mem_Ioi.mpr hl)]
    rw [hz l (by omega)]
    exact (congrFun (hvt l (by omega)) r.castSucc).trans (Matrix.one_apply_ne hl.ne)
  obtain ⟨B,hb,hbt,hB,hB'⟩ := adjust (A*V) i x (Ioc i r.castSucc) k j.val (by
    intro l hl; obtain ⟨h,h'⟩ := mem_Ioc.mp hl
    exact ⟨h,by have := Fin.le_def.mp h'; simp at this; omega,by omega⟩)
  refine ⟨_,(ha.mul hv |>.mul hb).weaken ?_,(hat.mul hvt).mul hbt,?_,?_⟩
  · rw [card_singleton,one_mul,Fin.card_Ioc,Fin.val_castSucc]
    have := Nat.mul_le_mul_right (budget 2 k) (show 1+(r.val-i.val) ≤ 2*k by omega)
    rw [add_mul,one_mul,mul_assoc] at this
    omega
  · funext l
    rw [hB]
    split
    · rfl
    next h =>
      rcases lt_trichotomy l i with hl|rfl|hl
      · rw [matrix_of_lt _ hl,h0 _ hl]
      · rw [matrix_diagonal,h1]
      exact he' l (by simp at h; omega)
  exact fun a hl hn => hB' a hn ((hA' _ hn).trans (hf _ hl))

theorem direct (hj : r.succ < j) (ht : Tail j.val g)
    (hi : i ∈ s) (hir : i < r.castSucc) (hk : r.val+2 ≤ i.val+k)
    (h : s.card ≤ 4 ∨ 27*(j.val-r.val) ≤ 200*amount (Ioo r.succ j) (matrix g i)) :
    rate.Move g r j s k := by
  obtain ⟨n,hw,hn⟩ := write_short (matrix g i) hj.le (le_refl j) (by simp)
  have he : rowList r.succ j (matrix g i) 0 = seg r.succ j (matrix g i) :=
    (seg_end _ _ hj _).symm
  rw [← he] at hw
  obtain ⟨H,htH,hI,hi',hc⟩ := clear g r i j k 0 1 n hir (by omega) hj (by decide) ht hw
  refine ⟨i,hi,H,n+(2*2+2*(k*budget 2 k)),j,by omega,le_rfl,htH,hI,hi',?_,by simpa only [add_assoc] using hc⟩
  simp only [rate,overhead,card_erase_of_mem hi,Nat.sub_self,add_zero,mul_one]
  have hpos := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  have hh : amount (Ioo r.succ j) (matrix g i) ≤ amount (Ioc r.succ j) (matrix g i) :=
    sum_le_sum_of_subset (by intro a; simp; omega)
  have hr : r.succ.val = r.val+1 := rfl
  rcases h with h|h
  · rw [min_eq_left (by omega),min_eq_left h]
    have hg : 400*(j.val-r.val)*s.card = 400*(j.val-r.val)*(s.card-1)+400*(j.val-r.val) :=
      by rw [← Nat.mul_succ,show (s.card-1).succ = s.card by omega]
    omega
  have := Nat.mul_le_mul_left (400*(j.val-r.val)) (show min (s.card-1) 4 ≤ min s.card 4 by omega)
  omega


theorem single (hj : r.succ < j) (ht : Tail j.val g)
    (hsp : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+k)
    (hp : r.succ ≤ c) (hc : c < j)
    (hr : 800*test g r.succ c j ≤ 1119*(j.val-r.succ.val))
    (hs : 5 ≤ s.card) (h : ∀ i ∈ s, ¬Can g r.succ c j i) :
    rate.Move g r j s k := by
  have hp' : ∀ i ∈ s, i ≤ r.succ := fun i hi => (hsp i hi).1.le.trans (by simp [Fin.le_def])
  obtain ⟨y,hy,hw⟩ := heavy ht hp hc hs hp' h
  obtain ⟨i,hi,h1,h0⟩ := hy.pivot hp'
  obtain ⟨hir,hk⟩ := hsp i hi
  obtain ⟨l,hl,hl'⟩ := write_short (through g⁻¹ y) hp hc.le
    (fun a ha => hy.2.1 a (mem_Ioc.mp ha).1)
  obtain ⟨V,hv,hvt,hrow,hf⟩ := left_word _ hir hk hj h0 h1
    (fun a ha => hy.2.1 a (hc.trans ha)) hl
  have he : matrix (V*g) i = y := by
    rw [← through_row,hrow,through_mul,inv_mul_cancel,through_one]
  obtain ⟨n,hn,hn'⟩ := write_short y hp hc.le (fun a ha => hy.1 a (mem_Ioc.mp ha).1)
  rw [← he,seg_end _ _ hj] at hn
  obtain ⟨H,htH,hI,hi',hcost⟩ := clear (V*g) r i j k 0 1 n hir (by omega) hj
    (by decide) (hvt.mul ht) hn
  refine ⟨i,hi,H,l+4+2*(k*budget 2 k)+n+(2*2+2*(k*budget 2 k)),j,by omega,le_rfl,
    htH,hI,?_,?_,?_⟩
  · intro a ha hai ha'
    apply hi' a ha hai
    rw [← through_row,hf a ha hai]
    change through g (matrix (1:G) a) = _
    rw [through_row,one_mul,ha']
  · simp only [rate,overhead,card_erase_of_mem hi,Nat.sub_self,add_zero,mul_one,
      min_eq_right (by omega : 4 ≤ s.card-1),min_eq_right (by omega : 4 ≤ s.card)]
    have he' : r.succ.val = r.val+1 := rfl
    unfold test at hr
    omega
  intro b hb
  have hh := hv.inv.mul (hcost b hb)
  rw [inv_mul_cancel_left] at hh
  exact hh.weaken (by omega)

theorem move : rate.Valid := by
  intro d g r j s k hj hg ht hs hsp _
  by_cases h : s.card ≤ 4
  · obtain ⟨i,hi⟩ := hs
    exact direct hj ht hi (hsp _ hi).1 (hsp _ hi).2 (.inl h)
  obtain ⟨c,hp,hc,hr,hr'⟩ := critical g _ _ hj
  by_cases hn : ∀ i ∈ s, ¬Can g r.succ c j i
  · exact single hj ht hsp hp hc hr (by omega) hn
  push Not at hn
  obtain ⟨i,hi,hcan⟩ := hn
  rcases le_total (27*(j.val-r.val)) (200*amount (Ioo r.succ j) (matrix g i)) with hw|hw
  · exact direct hj ht hi (hsp _ hi).1 (hsp _ hi).2 (.inr hw)
  exact mask_move hj hg ht hi (hsp _ hi).1 (hsp _ hi).2 hp hc hcan hr' hw

theorem upper : upperCoefficient 2 ≤ 373/400 := by
  refine (rate.upper move).trans_eq ?_
  change (373:ℝ)/(2*(200:ℕ)) = _
  norm_num


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
