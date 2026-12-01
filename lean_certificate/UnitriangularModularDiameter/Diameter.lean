module

public import UnitriangularModularDiameter.Interleavings
public import UnitriangularModularDiameter.Reservoir
public import Mathlib.Data.Nat.Sqrt

/-! # The diameter criterion and integer feasibility (§1.5 and §2) -/

@[expose] public section

namespace UnitriangularModularDiameter

set_option autoImplicit false

variable {d m : ℕ}

/-- The ceiling of the square root, computed with Mathlib's integer square root. -/
def ceilSqrt (N : ℕ) : ℕ :=
  let r := N.sqrt
  if r * r = N then r else r + 1

theorem ceilSqrt_le_iff (N k : ℕ) : ceilSqrt N ≤ k ↔ N ≤ k * k := by
  unfold ceilSqrt
  dsimp only
  split
  · rename_i hsq
    simpa only [hsq] using (Nat.mul_self_le_mul_self_iff (m := N.sqrt) (n := k)).symm
  · rename_i hsq
    constructor
    · intro h
      exact (Nat.sqrt_lt.mp (Nat.lt_of_succ_le h)).le
    · intro h
      apply Nat.succ_le_of_lt
      apply lt_of_not_ge
      intro hk
      exact hsq (le_antisymm (Nat.sqrt_le N) (h.trans (Nat.mul_self_le_mul_self_iff.mpr hk)))

def tau (m : ℕ) : ℕ := ceilSqrt (2 * (m - 1))

/-- Equation (9), with the inventories of a single reservoir. -/
def Reservoir.MeetsDiameterCriterion (R : Reservoir d m) : Prop :=
  ∀ c, R.inventory c + max (R.maxSignWeight c) (tau m + 1) ≤ q m

theorem normalize_first_superdiagonal (g : Unitriangular d m) (_hm : 0 < m) :
    ∃ (signs : Fin d → ℤˣ) (φ : MulAut (Unitriangular d m)),
      (∀ h, matrix (φ h) = signDiagonal m signs * matrix h * signDiagonal m signs) ∧
      (∀ u v, (cayleyGraph d m).Adj (φ u) (φ v) ↔ (cayleyGraph d m).Adj u v) ∧
      ∀ c, (firstSuperdiagonal (φ g) c).val ≤ q m := by
  let _ : NeZero m := ⟨Nat.ne_of_gt _hm⟩
  let signs (c : Fin d) : ℤˣ := if (firstSuperdiagonal g c).val ≤ q m then 1 else -1
  obtain ⟨φ, hmatrix, hroot⟩ := sign_conjugation (m := m) signs
  let simple (c : Fin d) : Root d := ⟨(c.castSucc, c.succ), by
    change c.val < c.val + 1
    omega⟩
  have hsign (c : Fin d) : (simple c).signMultiplier signs = signs c := by
    have hcolors : (simple c).colors = {c} := by
      ext j
      simp only [Root.colors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change c.val ≤ j.val ∧ j.val < c.val + 1 ↔ j = c
      constructor
      · intro h
        exact Fin.ext (by omega)
      · rintro rfl
        omega
    simp [Root.signMultiplier, hcolors]
  have hgen (c : Fin d) :
      φ (generator m c) = generator m c ∨ φ (generator m c) = (generator m c)⁻¹ := by
    change φ (rootElement (simple c) 1) = rootElement (simple c) 1 ∨
      φ (rootElement (simple c) 1) = (rootElement (simple c) 1)⁻¹
    rw [hroot, hsign, mul_one]
    rcases Int.units_eq_one_or (signs c) with hc | hc
    · left
      simp [hc]
    · right
      simp [hc, rootElement_inv]
  have htwice (u : Unitriangular d m) : φ (φ u) = u := by
    apply Subtype.ext
    apply Units.ext
    change matrix (φ (φ u)) = matrix u
    rw [hmatrix, hmatrix]
    calc
      _ = (signDiagonal m signs * signDiagonal m signs) * matrix u *
          (signDiagonal m signs * signDiagonal m signs) := by simp only [mul_assoc]
      _ = _ := by rw [signDiagonal_mul_self, one_mul, mul_one]
  have hAdj (u v : Unitriangular d m) :
      (cayleyGraph d m).Adj u v → (cayleyGraph d m).Adj (φ u) (φ v) := by
    rw [cayleyGraph_adj_iff, cayleyGraph_adj_iff]
    rintro ⟨hne, c, hc | hc⟩
    · refine ⟨fun h => hne (φ.injective h), c, ?_⟩
      rw [← map_inv, ← map_mul, hc]
      exact hgen c
    · refine ⟨fun h => hne (φ.injective h), c, ?_⟩
      rw [← map_inv, ← map_mul, hc, map_inv]
      rcases hgen c with hp | hn
      · exact Or.inr (congrArg Inv.inv hp)
      · exact Or.inl (by rw [hn, inv_inv])
  refine ⟨signs, φ, hmatrix, ?_, ?_⟩
  · intro u v
    exact ⟨fun h => by simpa only [htwice] using hAdj (φ u) (φ v) h, hAdj u v⟩
  · intro c
    have hfirst : firstSuperdiagonal (φ g) c =
        ((signs c : ℤ) : ZMod m) * firstSuperdiagonal g c := by
      change matrix (φ g) (simple c).row (simple c).col = _
      rw [hmatrix, signDiagonal_entry, hsign]
      rfl
    rw [hfirst]
    by_cases hc : (firstSuperdiagonal g c).val ≤ q m
    · simpa only [signs, ite_eq_left hc, Units.val_one, Int.cast_one, one_mul] using hc
    · have hne : firstSuperdiagonal g c ≠ 0 := by
        intro h
        exact hc (by rw [h, ZMod.val_zero]; exact Nat.zero_le _)
      let _ : NeZero (firstSuperdiagonal g c) := ⟨hne⟩
      simp only [signs, ite_eq_right hc, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, ZMod.val_neg_of_ne_zero]
      have hm : m ≤ 2 * q m + 1 := by unfold q; omega
      omega

/-- The shortest length at least τ and |a| with the parity of a. -/
def completionCount (m : ℕ) (a : ℤ) : ℕ :=
  let lower := max (tau m) a.natAbs
  if Int.ModEq 2 (lower : ℤ) a then lower else lower + 1

private theorem completionCount_spec (m : ℕ) (a : ℤ) :
    AdmissibleCounts (completionCount m a) a ∧ tau m ≤ completionCount m a ∧
      completionCount m a ≤ max a.natAbs (tau m + 1) := by
  have habs : Int.ModEq 2 (a.natAbs : ℤ) a := by
    rcases le_total 0 a with ha | ha
    · rw [Int.ofNat_natAbs_of_nonneg ha]
    · rw [Int.ofNat_natAbs_of_nonpos ha]
      unfold Int.ModEq
      omega
  have hlo : a.natAbs ≤ max (tau m) a.natAbs := le_max_right _ _
  have hτ : tau m ≤ max (tau m) a.natAbs := le_max_left _ _
  unfold completionCount AdmissibleCounts
  dsimp only
  split
  · rename_i h
    exact ⟨⟨hlo, h⟩, hτ, max_le ((Nat.le_succ _).trans (le_max_right _ _)) (le_max_left _ _)⟩
  · rename_i h
    have hsmall : a.natAbs ≤ tau m := by
      by_contra! hlt
      rw [max_eq_right hlt.le] at h
      exact h habs
    have hparity : Int.ModEq 2 ((max (tau m) a.natAbs + 1 : ℕ) : ℤ) a := by
      rw [max_eq_left hsmall] at h ⊢
      unfold Int.ModEq at h ⊢
      push_cast
      omega
    refine ⟨⟨hlo.trans (Nat.le_succ _), hparity⟩, hτ.trans (Nat.le_succ _), ?_⟩
    rw [max_eq_left hsmall]
    exact le_max_right _ _

theorem reservoir_completion_counts (R : Reservoir d m) (_h : R.MeetsDiameterCriterion)
    (target : Fin d → ℕ) (_htarget : ∀ c, target c ≤ q m) :
    ∃ signs : ReservoirSigns d, ∀ c,
      let a := (target c : ℤ) - (R.word signs 0).netInventory c
      let T := completionCount m a
      AdmissibleCounts T a ∧ tau m ≤ T ∧ R.inventory c + T ≤ q m := by
  let desired (c : Fin d) : ℤ := (min (target c) (R.inventory c) : ℕ)
  obtain ⟨chosen, hchosen⟩ := reservoir_sign_approximation R desired (by
    intro c
    change Int.natAbs ((min (target c) (R.inventory c) : ℕ) : ℤ) ≤ R.inventory c
    rw [Int.natAbs_natCast]
    exact min_le_right _ _)
  let signs : ReservoirSigns d :=
    ⟨fun r c => if target c ≤ R.inventory c then chosen.selector r c else 1,
      fun j c => if target c ≤ R.inventory c then chosen.connector j c else 1⟩
  refine ⟨signs, fun c => ?_⟩
  let a := (target c : ℤ) - (R.word signs 0).netInventory c
  obtain ⟨hadmissible, hτ, hcount⟩ := completionCount_spec m a
  refine ⟨hadmissible, hτ, (Nat.add_le_add_left hcount _).trans ?_⟩
  have hbudget := _h c
  have hτBudget := (Nat.add_le_add_left (le_max_right (R.maxSignWeight c) (tau m + 1)) _).trans hbudget
  by_cases hc : target c ≤ R.inventory c
  · have hnet := reservoir_netInventory_congr_at_color R signs chosen 0 c
      (by intro r; simp [signs, hc]) (by intro j; simp [signs, hc])
    have habs : a.natAbs ≤ R.maxSignWeight c := by
      simpa only [a, hnet, desired, min_eq_left hc] using hchosen c
    exact (Nat.add_le_add_left (max_le_max habs le_rfl) _).trans hbudget
  · have hnet := (reservoir_netInventory_congr_at_color R signs (ReservoirSigns.positive d) 0 c
      (by intro r; simp [signs, ReservoirSigns.positive, hc])
      (by intro j; simp [signs, ReservoirSigns.positive, hc])).trans
        (reservoir_positive_netInventory R c)
    have ha : a = (target c : ℤ) - (R.inventory c : ℤ) := by dsimp only [a]; rw [hnet]
    have ha₀ : 0 ≤ a := by rw [ha]; omega
    have habs : a.natAbs = target c - R.inventory c := by
      have := Int.ofNat_natAbs_of_nonneg ha₀
      omega
    rw [habs]
    have ht := _htarget c
    omega

theorem reservoir_word_representation (R : Reservoir d m) (_hm : 0 < m)
    (_h : R.MeetsDiameterCriterion) (g : Unitriangular d m)
    (_hg : ∀ c, (firstSuperdiagonal g c).val ≤ q m) :
    ∃ (signs : ReservoirSigns d) (u : ReservoirParameters d m) (S : Word d),
      ((R.word signs u) ++ S).eval m = g ∧
      ∀ c, R.inventory c + S.literalInventory c ≤ q m := by
  let _ : NeZero m := ⟨Nat.ne_of_gt _hm⟩
  let target (c : Fin d) := (firstSuperdiagonal g c).val
  obtain ⟨signs, hcounts⟩ := reservoir_completion_counts R _h target _hg
  let a (c : Fin d) := (target c : ℤ) - (R.word signs 0).netInventory c
  let T (c : Fin d) := completionCount m (a c)
  let B := (R.word signs 0).eval m
  let b (p : Adjacent d) := secondSuperdiagonal g p -
    firstSuperdiagonal B p.first * (a p.second : ZMod m) - secondSuperdiagonal B p
  have hspan (p : Adjacent d) : 2 * (m - 1) ≤ interleavingSpanNumerator p T a := by
    calc
      _ ≤ tau m * tau m := (ceilSqrt_le_iff _ _).mp le_rfl
      _ ≤ T p.first * T p.second := Nat.mul_le_mul (hcounts p.first).2.1 (hcounts p.second).2.1
      _ ≤ _ := Nat.le_add_right _ _
  obtain ⟨S, hLiteral, hNet, hSecond⟩ :=
    corollary3 T a _hm (fun c => (hcounts c).1) hspan b
  have hSFirst (c : Fin d) : firstSuperdiagonal (S.eval m) c = (a c : ZMod m) := by
    rw [firstSuperdiagonal_word, hNet]
  have hfirst : firstSuperdiagonal (B * S.eval m) = firstSuperdiagonal g := by
    funext c
    rw [(first_two_superdiagonals_mul B (S.eval m)).1 c, hSFirst]
    have hB : firstSuperdiagonal B c = ((R.word signs 0).netInventory c : ZMod m) :=
      firstSuperdiagonal_word (R.word signs 0) c
    rw [hB]
    simp only [a, target, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  have hsecond : secondSuperdiagonal (B * S.eval m) = secondSuperdiagonal g := by
    funext p
    rw [(first_two_superdiagonals_mul B (S.eval m)).2 p, congrFun hSecond p, hSFirst]
    dsimp only [b]
    ring
  have hmember := (equal_first_two_superdiagonals_iff g (B * S.eval m)).mp ⟨hfirst.symm, hsecond.symm⟩
  have hrange : g * (B * S.eval m)⁻¹ ∈ Set.range (R.difference signs) := by
    rw [(corollary2 R _hm signs).2]
    exact hmember
  obtain ⟨u, hu⟩ := hrange
  change (R.word signs u).eval m * B⁻¹ = g * (B * S.eval m)⁻¹ at hu
  refine ⟨signs, u, S, ?_, fun c => ?_⟩
  · rw [Word.eval_append]
    calc
      _ = ((R.word signs u).eval m * B⁻¹) * (B * S.eval m) := by group
      _ = _ := by rw [hu]; group
  · rw [hLiteral]
    exact (hcounts c).2.2

/-- Theorem 2. A reservoir satisfying Equation (9) gives diameter d*q. -/
theorem theorem2 (R : Reservoir d m) (_hd : 2 ≤ d) (_hm : 0 < m)
    (_h : R.MeetsDiameterCriterion) :
    diameter d m = (d * q m : ℕ) := by
  apply le_antisymm ?_ (remark1_diameter_lower_bound _hm)
  have hdistance (g : Unitriangular d m) :
      (cayleyGraph d m).edist 1 g ≤ (d * q m : ℕ) := by
    obtain ⟨_, φ, _, hAdj, hg⟩ := normalize_first_superdiagonal g _hm
    obtain ⟨signs, u, S, heval, hbudget⟩ := reservoir_word_representation R _hm _h (φ g) hg
    have hInventory := reservoir_word_literalInventory R signs u
    have hlength : ((R.word signs u) ++ S).length ≤ d * q m := by
      rw [List.length_append, word_length_eq_sum_inventory (R.word signs u),
        word_length_eq_sum_inventory S, hInventory, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _ : Fin d, q m := Finset.sum_le_sum fun c _ => hbudget c
        _ = _ := by simp
    have hφ := (edist_le_iff_exists_word (φ g) (d * q m)).mpr
      ⟨(R.word signs u) ++ S, heval, hlength⟩
    let e : cayleyGraph d m ≃g cayleyGraph d m :=
      { toEquiv := φ.toEquiv, map_rel_iff' := hAdj _ _ }
    have hdist := e.edist_eq 1 g
    change (cayleyGraph d m).edist (φ 1) (φ g) = (cayleyGraph d m).edist 1 g at hdist
    rw [map_one] at hdist
    exact hdist ▸ hφ
  apply SimpleGraph.ediam_le_iff.mpr
  intro u v
  let e : cayleyGraph d m ≃g cayleyGraph d m :=
    { toEquiv := Equiv.mulLeft u⁻¹
      map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right }
  have hdist := e.edist_eq u v
  change (cayleyGraph d m).edist (u⁻¹ * u) (u⁻¹ * v) = (cayleyGraph d m).edist u v at hdist
  rw [inv_mul_cancel] at hdist
  exact hdist ▸ hdistance (u⁻¹ * v)

theorem diameter_rank_one (_hm : 0 < m) : diameter 1 m = (q m : ℕ) := by
  have hinj : Function.Injective (firstSuperdiagonal (d := 1) (m := m)) := by
    intro g h heq
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    change matrix g i j = matrix h i j
    fin_cases i <;> fin_cases j
    · rw [matrix_diagonal, matrix_diagonal]
    · exact congrFun heq (0 : Fin 1)
    · have hlt : (0 : Fin 2) < 1 := by decide
      exact (matrix_of_lt g hlt).trans (matrix_of_lt h hlt).symm
    · rw [matrix_diagonal, matrix_diagonal]
  refine le_antisymm ?_ (by simpa using remark1_diameter_lower_bound (d := 1) _hm)
  apply SimpleGraph.ediam_le_iff.mpr
  intro u v
  obtain ⟨w, hw, hlen⟩ := exists_short_word_with_firstSuperdiagonal _hm
    (firstSuperdiagonal (u⁻¹ * v))
  have hd := (edist_le_iff_exists_word (u⁻¹ * v) (q m)).mpr
    ⟨w, hinj hw, by simpa using hlen⟩
  let e : cayleyGraph 1 m ≃g cayleyGraph 1 m :=
    { toEquiv := Equiv.mulLeft u⁻¹
      map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right }
  have hdist := e.edist_eq u v
  change (cayleyGraph 1 m).edist (u⁻¹ * u) (u⁻¹ * v) = (cayleyGraph 1 m).edist u v at hdist
  rw [inv_mul_cancel] at hdist
  exact hdist ▸ hd

/-- Corollary 4. Size three means two colors. -/
theorem corollary4 (_hm : 12 ≤ m) : diameter 2 m = (2 * q m : ℕ) := by
  have hq : 6 ≤ q m := by unfold q; omega
  have hm : m ≤ 2 * q m + 1 := by unfold q; omega
  have hqReal : (6 : ℝ) ≤ q m := by exact_mod_cast hq
  have hmReal : (m : ℝ) ≤ 2 * (q m : ℝ) + 1 := by exact_mod_cast hm
  have hsq : 2 * (m - 1) ≤ (q m - 1) * (q m - 1) := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ m by omega),
      Nat.cast_sub (show 1 ≤ q m by omega), Nat.cast_one]
    nlinarith only [hmReal, mul_nonneg (sub_nonneg.mpr hqReal) (Nat.cast_nonneg (α := ℝ) (q m))]
  have htau : tau m ≤ q m - 1 := (ceilSqrt_le_iff _ _).mpr hsq
  obtain ⟨R⟩ : Nonempty (Reservoir 2 m) := reservoir_rank_two_exists
  obtain ⟨_, hInventory, hWeight⟩ := reservoir_rank_two_empty R (ReservoirSigns.positive 2) 0
  apply theorem2 R le_rfl (by omega)
  intro c
  rw [hInventory, hWeight]
  simp only [Pi.zero_apply, zero_max, zero_add]
  omega

/-- The feasibility check at the beginning of §2. -/
def InventoryFeasible (d m : ℕ) : Prop :=
  ∃ z : Allocation d, ValidAllocation (m - 1) z ∧
    ∀ c, allocationInventory (m - 1) z c +
      max (allocationMaxSignWeight (m - 1) z c) (tau m + 1) ≤ q m

theorem inventoryFeasible_iff_reservoir (_hm : 2 ≤ m) :
    InventoryFeasible d m ↔
      ∃ R : Reservoir d m, R.UsesParetoInventories ∧ R.MeetsDiameterCriterion := by
  constructor
  · rintro ⟨z, hz, hbudget⟩
    obtain ⟨R, hR, hrz⟩ := reservoir_of_allocation _hm z hz
    obtain ⟨_, hInventory, hWeight⟩ := reservoir_allocation_formulas R hR
    refine ⟨R, hR, ?_⟩
    unfold Reservoir.MeetsDiameterCriterion
    intro c
    rw [hInventory, hWeight, hrz]
    exact hbudget c
  · rintro ⟨R, hR, hbudget⟩
    obtain ⟨hz, hInventory, hWeight⟩ := reservoir_allocation_formulas R hR
    refine ⟨R.allocation, hz, fun c => ?_⟩
    rw [← hInventory, ← hWeight]
    exact hbudget c

/-- A linear formulation with a binary variable for each inventory choice. -/
def LinearInventoryFeasible (d m : ℕ) : Prop :=
  ∃ (z : Allocation d) (used : Triple d → InventoryVector → Bool),
    ValidAllocation (m - 1) z ∧
    (∀ t, ∀ v ∈ paretoInventories (m - 1), z t v ≤ if used t v then t.selectorCount else 0) ∧
    ∀ c : Fin d,
      let H := allocationInventory (m - 1) z c
      H + tau m + 1 ≤ q m ∧
      ∀ t, ∀ v ∈ paretoInventories (m - 1),
        H + t.inventory v c ≤ q m + (if used t v then 0 else t.inventory v c)

theorem inventoryFeasible_iff_linear :
    InventoryFeasible d m ↔ LinearInventoryFeasible d m := by
  constructor
  · rintro ⟨z, hz, hbudget⟩
    let used (t : Triple d) (v : InventoryVector) : Bool := decide (0 < z t v)
    refine ⟨z, used, hz, ?_, ?_⟩
    · intro t v hv
      by_cases h : 0 < z t v
      · have hb : z t v ≤ t.selectorCount := by
          rw [← hz.2 t]
          exact Finset.single_le_sum (f := z t) (fun v _ => Nat.zero_le _) hv
        simpa [used, h] using hb
      · simp [used, Nat.eq_zero_of_not_pos h]
    · intro c
      let H := allocationInventory (m - 1) z c
      have hb := hbudget c
      have hτ : H + (tau m + 1) ≤ q m :=
        (Nat.add_le_add_left (le_max_right _ _) _).trans hb
      refine ⟨by omega, fun t v hv => ?_⟩
      by_cases h : 0 < z t v
      · have hinner : t.inventory v c ≤ (paretoInventories (m - 1)).sup
            (fun v => if 0 < z t v then t.inventory v c else 0) := by
          simpa only [ite_eq_left h] using
            (Finset.le_sup (f := fun v => if 0 < z t v then t.inventory v c else 0) hv)
        have houter : t.inventory v c ≤ allocationMaxSignWeight (m - 1) z c := by
          unfold allocationMaxSignWeight
          have hsup := Finset.le_sup (f := fun t : Triple d => (paretoInventories (m - 1)).sup
            fun v => if 0 < z t v then t.inventory v c else 0) (Finset.mem_univ t)
          exact hinner.trans (hsup.trans (le_max_right _ _))
        have hbudget' : H + t.inventory v c ≤ q m :=
          (Nat.add_le_add_left (houter.trans (le_max_left _ _)) _).trans hb
        simpa [used, h, H] using hbudget'
      · have hH : H ≤ q m := by omega
        simpa [used, h, H] using Nat.add_le_add_right hH (t.inventory v c)
  · rintro ⟨z, used, hz, hUse, hbudget⟩
    refine ⟨z, hz, fun c => ?_⟩
    let H := allocationInventory (m - 1) z c
    have hτ : H + tau m + 1 ≤ q m := (hbudget c).1
    have hWeight : allocationMaxSignWeight (m - 1) z c ≤ q m - H := by
      unfold allocationMaxSignWeight
      apply max_le
      · split_ifs <;> omega
      · apply Finset.sup_le_iff.mpr
        intro t _
        apply Finset.sup_le_iff.mpr
        intro v hv
        by_cases h : 0 < z t v
        · have hu : used t v = true := by
            have hu := hUse t v hv
            cases he : used t v
            · have : z t v = 0 := by simpa [he] using hu
              omega
            · rfl
          have hbudget' : H + t.inventory v c ≤ q m := by
            simpa [H, hu] using (hbudget c).2 t v hv
          rw [ite_eq_left h]
          omega
        · rw [ite_eq_right h]
          exact Nat.zero_le _
    have hmax := max_le hWeight (show tau m + 1 ≤ q m - H by omega)
    change H + max (allocationMaxSignWeight (m - 1) z c) (tau m + 1) ≤ q m
    omega

theorem diameter_of_inventoryFeasible (_hd : 3 ≤ d) (_hm : 2 ≤ m)
    (_h : InventoryFeasible d m) :
    diameter d m = (d * q m : ℕ) := by
  obtain ⟨R, _, hbudget⟩ := (inventoryFeasible_iff_reservoir _hm).mp _h
  exact theorem2 R (by omega) (by omega) hbudget

end UnitriangularModularDiameter
