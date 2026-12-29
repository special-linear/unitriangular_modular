module

public import FixedModulusAsymptotics.Lower.Counting.Envelope
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Traces

open Pivots Finset


variable {d m : ℕ}


variable {z y t : ℝ} {A : ℕ → State (d+1) → ℝ}

local notation "G" => Unitriangular d m

theorem repr_word [NeZero m] (g : G) :
    ∃ w : Word d, w.eval m = g ∧ Admissible m w ∧ w.length ≤ (diameter d m).toNat := by
  have hf : diameter d m ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp cayleyGraph_connected
  obtain ⟨v,hv,hl⟩ := (edist_le_iff_exists_word g (diameter d m).toNat).mp
    (SimpleGraph.edist_le_ediam.trans (ENat.natCast_toNat hf).symm.le)
  have wf := InvImage.wf (fun w : Word d => w.map Prod.fst)
    (List.Shortlex.wf wellFounded_lt)
  obtain ⟨w, hw, hmin⟩ := wf.has_min {w | w.eval m = g} ⟨v, hv⟩
  change w.eval m = g at hw
  have ha : Admissible m w :=
    (admissible_iff w).mpr fun z hz => hmin z (hz.trans hw)
  exact ⟨w, hw, ha, (ha v (hv.trans hw.symm)).1.trans hl⟩

theorem zero_invs (d : ℕ) : invs (id : State (d+1)) = 0 := by
  unfold invs
  apply sum_eq_zero; intro i _
  apply sum_eq_zero; intro j _
  simp only [id_eq]; split_ifs <;> omega

/-- Only finite truncations of the trace series are needed for the word count. -/
theorem count_words (h : Continuation d z y A) (hm : 2 ≤ m) (hd : m ≤ d+1)
    (hy : 0 < y) (hy' : y < 1) (hr : 1 ≤ z/y) (hr' : z/y ≤ 2^8)
    (ht : 0 < t) (ht' : t ≤ 1) (hlee : lee m t ≤ y/(1-y)) :
    ((m:ℝ)*z/y)^((d+1).choose 2) * t^(diameter d m).toNat ≤
      ((↑(d+1:ℕ):ℝ)^(17*(d+1))) * A 0 id := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : Fact (Nat.minFac m).Prime := ⟨Nat.minFac_prime (by omega)⟩
  choose u hu using fun g : G => repr_word g⁻¹
  let w (g : G) := (u g).inverse
  have hw (g : G) : (w g).eval m = g := by unfold w; rw [inverse_eval,(hu g).1,inv_inv]
  let L := (diameter d m).toNat
  have hw' (g : G) : (w g).length = (u g).length := by simp [w,Word.inverse]
  obtain ⟨s,hs⟩ := selected (Nat.minFac_dvd m) hd w hw L
    (fun g => (hw' g).le.trans (hu g).2.2) hr hr' ht ht'
  rw [mul_div_assoc]
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  choose l hl using fun g : G => compress (u g) (hu g).2.1 none (by simp [allowed])
  have he (g : G) : eval (l g) = g⁻¹ := (hl g).2.1.trans (hu g).1
  have hi : Function.Injective l := by
    intro g g' hgg
    apply inv_injective
    rw [← he,← he,hgg]
  have hr0 : 0 < z/y := by linarith
  have hb := total h hy hy' hr ht hlee (s.sup fun g => (l g).length) none id
    Function.injective_id (by simp [desc])
  simp only [cap,zero_invs,pow_zero,one_mul,factor,start,Option.elim] at hb
  refine le_trans ?_ hb
  have hsub : s.image l ⊆ scripts m none (s.sup fun g => (l g).length) := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact mem_scripts (hl g).1 (le_sup (f := fun g => (l g).length) hg)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (f := wt (z/y) t id) (by intros; unfold wt; positivity))
  rw [sum_image hi.injOn]
  refine sum_le_sum fun g _ => ?_
  unfold wt
  rw [(hl g).2.2.2 id,← inverse_play,hw']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.le ht' (hl g).2.2.1) (by positivity)

def Envelope (z y : ℝ) : Prop :=
  ∃ K : ℕ, ∀ᶠ d : ℕ in atTop, ∃ A, Continuation d z y A ∧
    A 0 id ≤ (↑(d+1:ℕ):ℝ)^(K*(d+1))

theorem Envelope.bound (h : Envelope z y) (hm : 2 ≤ m)
    (hy : 0 < y) (hy' : y < 1) (hr : 1 ≤ z/y) (hr' : z/y ≤ 2^8)
    (ht : 0 < t) (ht' : t ≤ 1) (hlee : lee m t ≤ y/(1-y)) :
    TraceBound m z y t := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨D,hD⟩ := eventually_atTop.1 hK
  refine ⟨17+K,eventually_atTop.2 ⟨D+m,?_⟩⟩
  rintro (_|d) hd
  · omega
  obtain ⟨A,hA,h0⟩ := hD d (by omega)
  rw [Nat.add_sub_cancel,add_mul,pow_add]
  exact (count_words hA hm (by omega) hy hy' hr hr' ht ht' hlee).trans
    (mul_le_mul_of_nonneg_left h0 (by positivity))

end Traces

end UnitriangularModularDiameter.FixedModulus
