module

public import FixedModulusDiameter.Pivots

/-! # Accounting for compulsory operations in Propositions 1–2 -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Pivots

set_option autoImplicit false
noncomputable section
open Classical

variable {n : ℕ} {K : Type} [Field K]
variable {A B : Mat n K} {π : Fin n → Fin n} {x y : Fin n} {e : K}

def block (k : ℕ) (i : Fin n) : ℕ :=
  if i.val < k then 0 else if i.val < n-k then 1 else 2

/-- Reversal except for the middle two positions in even size. -/
def target (i : Fin n) : Fin n :=
  if i.val < (n-1)/2 ∨ n-1-i.val < (n-1)/2 then ⟨n-1-i.val, by omega⟩ else i

theorem target_val (i : Fin n) :
    (target i).val = if i.val < (n-1)/2 ∨ n-1-i.val < (n-1)/2 then n-1-i.val else i.val := by
  unfold target
  split <;> rfl

theorem target_order (h : x < y) : target y < target x ↔
    ¬(2 * y.val = n ∧ x.val + 1 = y.val) := by
  rw [Fin.lt_def, target_val, target_val]
  split_ifs <;> omega

/-- Until a boundary of the three blocks is used, adjacent blocks
have no coupling in B, and their pivots lie in reversed blocks. -/
def Clean (k : ℕ) (B : Mat n K) (π : Fin n → Fin n) : Prop :=
  if 2*k = n then
    π = target ∧ ∀ i j, block k i = block k j → B i j = (1 : Mat n K) i j
  else
    (∀ i, block k (π i) + block k i = 2) ∧
    ∀ i j, block k i = block k j + 1 → B i j = 0

def boundary (y : Fin n) := min y.val (n-y.val)

private theorem inside {k : ℕ} (adj : x.val + 1 = y.val) (hk : 2*k ≤ n)
    (hne : k ≠ boundary y) : block k x = block k y := by
  unfold boundary at hne
  unfold block
  split_ifs <;> omega

private theorem preserve_outer {k : ℕ} (hs : block k x = block k y)
    (hπ : ∀ i, block k (π i) + block k i = 2)
    (hb : ∀ i j, block k i = block k j + 1 → B i j = 0) :
    (∀ i, block k (nextPerm B π x y e i) + block k i = 2) ∧
    ∀ i j, block k i = block k j + 1 → update B π x y e i j = 0 := by
  constructor
  · intro i
    unfold nextPerm
    split
    · change block k (π (Equiv.swap x y i)) + _ = _
      have h := hπ (Equiv.swap x y i)
      have hh : block k (Equiv.swap x y i) = block k i := by
        simp only [Equiv.swap_apply_def]
        split_ifs <;> subst_vars <;> first | rfl | exact hs | exact hs.symm
      rwa [hh] at h
    exact hπ i
  intro i j hij
  rw [update_apply]
  have hz (a : Fin n) (ha : block k a = block k i) :
      (if j = y then B a y + e * B a x else B a j) = 0 := by
    split
    · subst j
      rw [hb a y (by omega), hb a x (by omega), mul_zero, add_zero]
    exact hb a j (by omega)
  by_cases hi : i = x ∨ i = y
  · have hh : block k x = block k i := by rcases hi with rfl | rfl <;> omega
    simp only [hz x hh, hz y (hs.symm.trans hh), mul_zero, sub_zero, hz i rfl, ite_self]
  simp [not_or.mp hi, hz i rfl]

private theorem preserve_center {k : ℕ} (adj : x.val + 1 = y.val)
    (hk : 2*k = n) (hne : k ≠ boundary y)
    (hb : ∀ i j, block k i = block k j → B i j = (1 : Mat n K) i j) :
    Clean k (update B target x y e) (nextPerm B target x y e) := by
  have hs := inside adj hk.le hne
  have hxy : x < y := by omega
  have hl := (target_order hxy).mpr (by unfold boundary at hne; omega)
  have hd : delta B x y e = 1 := by
    rw [delta, hb y x hs.symm, Matrix.one_apply_ne hxy.ne.symm, mul_zero, add_zero]
  have hn : ¬ Exchanges B target x y e := by simp [Exchanges, hd, hl.not_gt]
  rw [Clean, ite_eq_left hk, nextPerm, ite_eq_right hn]
  refine ⟨rfl, ?_⟩
  intro i j hij
  rw [update_apply]
  by_cases hi : i = x
  · subst i
    by_cases hj : j = y
    · subst j
      simp [hd, hb x x rfl, hb y y rfl, hb x y hs, hb y x hs.symm, hxy.ne, hxy.ne.symm]
    simp [hd, hj, hb x j hij, hb y j (hs.symm.trans hij), Matrix.one_apply_ne (Ne.symm hj)]
  by_cases hi' : i = y
  · subst i
    by_cases hj : j = y
    · subst j
      simp [hd, hn, hxy.ne.symm, hb y y rfl, hb y x hs.symm]
    simp [hd, hn, hj, hxy.ne.symm, hb y j hij]
  by_cases hj : j = y
  · subst j
    simp [hi, hi', hb i y hij, hb i x (hij.trans hs.symm), Matrix.one_apply_ne hi]
  simp [hi, hi', hj, hb i j hij]

theorem Clean.preserve {k : ℕ} (h : Clean k B π) (adj : x.val + 1 = y.val)
    (hk : 2*k ≤ n) (hne : k ≠ boundary y) :
    Clean k (update B π x y e) (nextPerm B π x y e) := by
  unfold Clean at h
  split at h
  · rename_i he
    obtain ⟨rfl,hb⟩ := h
    exact preserve_center adj he hne hb
  · rename_i he
    rw [Clean, ite_eq_right he]
    exact preserve_outer (inside adj hk hne) h.1 h.2

theorem Clean.first (adj : x.val + 1 = y.val) (h : Clean (boundary y) B π) :
    if 2 * y.val = n then π x < π y else π y < π x ∧ B y x = 0 := by
  unfold Clean boundary at h
  split
  · rename_i hm
    rw [ite_eq_left (show 2 * min y.val (n - y.val) = n by omega)] at h
    rw [h.1, Fin.lt_def, target_val, target_val]
    split_ifs <;> omega
  · rename_i hm
    rw [ite_eq_right (show 2 * min y.val (n - y.val) ≠ n by omega)] at h
    have hh : block (boundary y) y = block (boundary y) x + 1 := by
      unfold block boundary
      split_ifs <;> omega
    refine ⟨?_, h.2 _ _ hh⟩
    have h₁ := h.1 x
    have h₂ := h.1 y
    have h₃ : block (boundary y) (π y) < block (boundary y) (π x) := by
      unfold boundary at *
      omega
    unfold block at h₃
    split_ifs at h₃ <;> omega

/-- Each pair of cuts costs one compulsory stationary step. The central
cut costs two, since its first use creates an inversion. -/
def debt (B : Mat n K) (π : Fin n → Fin n) : ℕ :=
  ∑ i : Fin (n/2), if Clean (i.val+1) B π then
    (if 2*(i.val+1) = n then 2 else 1) else 0

private theorem payment (adj : x.val + 1 = y.val) :
    debt B π ≤ debt (update B π x y e) (nextPerm B π x y e) +
      (if Clean (boundary y) B π then (if 2*y.val = n then 2 else 1) else 0) := by
  let j : Fin (n/2) := ⟨boundary y - 1, by unfold boundary; omega⟩
  have hj : j.val + 1 = boundary y := by dsimp [j,boundary]; omega
  let c : ℕ := if Clean (boundary y) B π then (if 2*y.val = n then 2 else 1) else 0
  have hc : c = ∑ i : Fin (n/2), if i = j then c else 0 := by simp
  unfold debt
  refine le_trans ?_ (le_of_eq (congrArg (fun z => _ + z) hc.symm))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = j
  · subst i
    have hh : 2 * boundary y = n ↔ 2*y.val = n := by unfold boundary; omega
    simp only [hj, ↓reduceIte, c, hh]
    omega
  have hne : i.val + 1 ≠ boundary y := by omega
  split
  · rename_i h
    rw [ite_eq_left (h.preserve adj (by omega) hne)]
    omega
  exact Nat.zero_le _

def potential (A B : Mat n K) (π : Fin n → Fin n) :=
  2 * (invs π + debt B π) + marked A B π

theorem potential_step (h : Flag (Matrix.transvection x y e * A) B π)
    (adj : x.val + 1 = y.val) (he : e * e = 1) :
    potential (Matrix.transvection x y e * A) B π ≤
      potential A (update B π x y e) (nextPerm B π x y e) + 2 := by
  unfold potential
  have hp := payment (B := B) (π := π) (e := e) adj
  have hi := invs_swap adj π
  by_cases hs : Exchanges B π x y e
  · rw [marks_exchange h adj he hs]
    have hn : nextPerm B π x y e = π ∘ Equiv.swap x y := ite_eq_left hs
    rw [← hn] at hi
    by_cases hc : Clean (boundary y) B π
    · have hfirst := hc.first adj
      rw [ite_eq_left hc] at hp
      split at hfirst
      · rename_i hm
        rw [ite_eq_left hm] at hp
        rw [ite_eq_left hfirst, ite_eq_right hfirst.not_gt] at hi
        omega
      · rcases hs with hl | hz
        · exact (hfirst.1.not_gt hl).elim
        simp [delta, hfirst.2] at hz
    rw [ite_eq_right hc] at hp
    split_ifs at hi <;> omega
  · have hm := marks_still h adj hs
    have hn : nextPerm B π x y e = π := ite_eq_right hs
    have hi' := congrArg invs hn
    by_cases hc : Clean (boundary y) B π
    · have hfirst := hc.first adj
      rw [ite_eq_left hc] at hp
      split at hfirst
      · exact (hs (.inl hfirst)).elim
      rename_i hne
      rw [ite_eq_right hne] at hp
      rw [ite_eq_left hfirst.2] at hm
      omega
    rw [ite_eq_right hc] at hp
    split_ifs at hm <;> omega

theorem terminal (hn : 3 ≤ n) (h : Flag 1 B π) : potential 1 B π = 0 := by
  have hid (i : Fin n) : π i = i := by
    rcases lt_trichotomy (π i) i with hl | he | hg
    · have hr := h.right _ _ hl
      rw [Matrix.mul_one, h.diag] at hr
      exact (one_ne_zero hr).elim
    · exact he
    · exact (h.pivot i (by rw [Matrix.mul_one, h.lower _ _ hg])).elim
  have hd : debt B π = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    intro hc
    let j : Fin n := ⟨0, by omega⟩
    unfold Clean at hc
    split at hc
    · have hj := hid j
      rw [hc.1] at hj
      have hh := target_val j
      rw [hj] at hh
      dsimp [j] at hh
      split at hh <;> omega
    · have hh := hc.1 j
      rw [hid] at hh
      unfold block at hh
      dsimp [j] at hh
      omega
  have hinv : invs π = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [hid,hid,ite_eq_right (by omega)]
  simp [potential, hd, hinv, marked, hid, h.diag, unusual]

end

end UnitriangularModularDiameter.FixedModulus.Pivots
