module

public import ExactDiameters.Binary.Tower.DuoPair
public import ExactDiameters.Binary.Tower.TowerClimb
public import BinaryLadder
import Std.Tactic.BVDecide

/-! # Necessary lower bounds for the four unshifted columns -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {a : ByteArray} {k t p q l j r s d : ℕ} {keys : List ℕ}
    {f : Key → Bool} {b : Key} {g : Wide}

private theorem zero11 (g : Wide) : turn11 g 0 = g.w &&& 1023 := by
  simp only [turn11,applyCol,columns,units]
  bv_decide

private theorem zero10 (g : Key) : turn10 g 0 = g.v &&& 511 := by
  simp only [turn10,applyCol,columns,units]
  bv_decide

theorem floor11_true (guard : Guard11 keys t) (h : Missing keys g) :
    floor11 t g = true := by
  have one (u : Wide) (hu : Missing keys u) : t ≤ (at11 u).cost := by
    obtain ⟨x,i,hi,he,eq⟩ := right11 u (by decide : 0 < 1024)
    have hl := guard i hi 0 (by decide) x (missing_congr eq.symm hu)
    change i = (turn11 u 0).toNat at he
    rw [zero11] at he
    change i = last u at he
    rw [show (build 0).cost = 0 by decide,Nat.add_zero,he,← plan_eq] at hl
    exact hl
  simp only [floor11,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨one _ h,one _ (missing_mirror h)⟩,one _ (missing_inv h),one _ (missing_mirror (missing_inv h))⟩

theorem floor10_true (guard : Guard10 k f t) (h : Open10 k f b) :
    floor10 t b = true := by
  have one (u : Key) (hu : Open10 k f u) : t ≤ (at10 u).cost := by
    obtain ⟨x,i,hi,he,eq⟩ := right10 u (by decide : 0 < 512)
    have hl := guard i hi 0 (by decide) x (open10_congr eq.symm hu)
    change i = (turn10 u 0).toNat at he
    rw [zero10] at he
    change i = col10 u at he
    rw [show (guide 9 0).cost = 0 by decide,Nat.add_zero,he] at hl
    rw [at10,exact10 (col10_lt u)]
    exact hl
  simp only [floor10,min10,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨one _ h,one _ (open10_mirror h),one _ (open10_inv h),one _ (open10_mirror (open10_inv h))⟩

theorem exclude11 (ha : labels a = true) (guard : Guard11 keys t) (h : Missing keys g) :
    assess11 a keys (suite p q l j r s) t g ≠ true := by
  simp only [assess11,suite,floor11_true guard h,Bool.not_true,Bool.false_or]
  intro hyes
  have hh : 65 ≤ length11 g := h.1.1
  rcases Bool.or_eq_true_iff.mp hyes with hyes|hyes
  · rcases Bool.or_eq_true_iff.mp hyes with hyes|hyes
    · change double11 a (atlas11 q s) 64 g = true at hyes
      have := double11_sound ha hyes
      omega
    · have := test11_sound ha hyes
      omega
  change promote11 a keys (first11 j) t g = true at hyes
  exact reject11 (limit := j) ha guard h hyes

theorem exclude10 (ha : labels a = true) (guard : Guard10 k f t) (hk : 0 < k) (h : Open10 k f b) :
    assess10 a f (suite p q l j r s) k t d b ≠ true := by
  simp only [assess10,suite,floor10_true guard h,Bool.not_true,Bool.false_or]
  intro hyes
  have hh : k ≤ len b := h.1.1
  rcases Bool.or_eq_true_iff.mp hyes with hyes|hyes
  · rcases Bool.or_eq_true_iff.mp hyes with hyes|hyes
    · change double10 a (atlas10 p r) (k-1) b = true at hyes
      have := double10_sound ha hyes
      omega
    · have := test_sound ha hyes
      omega
  change promote10 a f (first10 l) k t d b = true at hyes
  exact reject10 (limit := l) (depth := d) ha guard hk h hyes

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Combining single and joint column checks -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000

variable {a : ByteArray} {k t p q l j r s d layers base depth m u : ℕ}
    {keys ts : List ℕ} {f : Key → Bool} {xs : List Request}

theorem residuals (ha : labels a = true) (h : run9 a base depth xs = true)
    (hb : ∀ i, k-43 ≤ i → i < u → 0 < k-i ∧ base ≤ k-i ∧ i ∈ ts)
    (hm : ∀ x ∈ requests a f (suite p q l j r s) k m d ts, x ∈ xs) :
    Guard10 k f u := by
  induction u with
  | zero => exact fun _ _ _ _ _ _ => Nat.zero_le _
  | succ u ih =>
    by_cases hr : u < k-43
    · exact fun i hi j hj x h => Nat.le_trans hr (initial10 i hi j hj x h)
    obtain ⟨hl,hu,hin⟩ := hb u (by omega) (by omega)
    have hmem : require9 a (k-u) m (lifts10 a f (suite p q l j r s) k d u) ∈ xs :=
      hm _ (List.mem_map.mpr ⟨u,hin,rfl⟩)
    have hg := ih (fun i hi hi' => hb i hi (by omega))
    exact hg.advance (by omega) (accept := assess10 a f (suite p q l j r s) k u d)
      (fun _ hx => exclude10 ha hg (by omega) hx) (tasks_complete ha h hl hu hmem)

theorem upper10_sound (ha : labels a = true) (hk : 0 < k)
    (test : upper10Check a f (suite p q l j r s) k t d layers = true) (guard : Guard10 k f t) :
    ∀ x, ¬Open10 k f x := by
  apply close10 (p := enclose10 a f (suite p q l j r s) k t d) guard _ test
  intro b hb
  simp only [enclose10,odd10 hb.1,bne_self_eq_false,Bool.false_or]
  exact exclude10 ha guard hk hb

theorem upper11_sound (ha : labels a = true)
    (test : upper11Check a keys (suite p q l j r s) t layers = true) (guard : Guard11 keys t) :
    Covers 10 2 65 keys := by
  apply top_cover
  apply close11 (p := enclose11 a keys (suite p q l j r s) t) guard _ test
  intro g hg
  rw [enclose11,odd11 hg.1,Bool.not_true,Bool.false_or]
  exact exclude11 ha guard hg

theorem completed_cost (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (hg : Guard10 (65-t) (lifts11 a keys (suite p q l j r s) t) u)
    (test : upper10Check a (lifts11 a keys (suite p q l j r s) t) (suite p q l j r s)
      (65-t) u d layers = true) : Guard11 keys (t+1) :=
  h.advance (by omega) (accept := assess11 a keys (suite p q l j r s) t)
    (fun _ hx => exclude11 ha h hx) (no_open10 (upper10_sound ha (by omega) test hg))

theorem rung_sound (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (range : ∀ i, 65-t-43 ≤ i → i < u → 0 < 65-t-i ∧ i ∈ ts)
    (check : rung a keys (suite p q l j r s) t u m d layers ts = true) :
    Guard11 keys (t+1) := by
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp check
  refine completed_cost ha h ht ?_ hh
  refine residuals (k := 65-t) (ts := ts) (m := m) (d := d) ha hl ?_ (fun _ hx => hx)
  intro i hi hu
  obtain ⟨hp,hm⟩ := range i hi hu
  exact ⟨hp,by omega,hm⟩

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end
