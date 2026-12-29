module

public import ExactDiameters.Insertion.GapWitness

/-! # Only covered pairs may leave the array of unfinished jobs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

open Bits

variable {m i j z : ℕ} {a : Jobs} {ts : List Pairing} {P : Prop}

theorem bit_full (hm : m ≤ 20) (hz : z < m) : hit (full m) z = true := by
  have he : 2^m ≤ (2:ℕ)^20 := Nat.pow_le_pow_right (by decide) hm
  change ((2^m-1) % 2^64).testBit z = true
  rw [Nat.mod_eq_of_lt (by omega), Nat.testBit_two_pow_sub_one, decide_eq_true hz]

theorem bit_remainder (h : z < m) (hm : m ≤ 20) (u : UInt64) :
    hit (u.toNat % base m).toUInt64 z = hit u z := by
  change ((u.toNat % 2^m)%2^64).testBit z = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true h,
    decide_eq_true (by omega : z < 64), Bool.true_and, Bool.true_and]
  rfl

def Pending (m i j z : ℕ) (a : Jobs) : Prop :=
  ∃ x ∈ a, x / base m = i*size m+j ∧ hit (x % base m).toUInt64 z = false

theorem pending_ne (h : Pending m i j z a) : a.isEmpty ≠ true := by
  intro he
  rw [Array.isEmpty_iff] at he
  subst a
  obtain ⟨x,hx,_⟩ := h
  simp at hx

theorem pending_push (h : Pending m i j z a) (x : ℕ) : Pending m i j z (a.push x) := by
  obtain ⟨b,hb,hh⟩ := h
  exact ⟨b,Array.mem_push.mpr (Or.inl hb),hh⟩

theorem update_keeps (h : Pending m i j z a)
    (n scale l k : ℕ) (total mask : UInt64) :
    Pending m i j z (update m n scale total ts a l k mask) := by
  unfold update
  dsimp only
  split
  · exact h
  · exact pending_push h _

theorem update_puts (hm : m ≤ 20) (hz : z < m) (ht : ∀ t ∈ ts, Justified m i j z P t)
    (hp : ¬P) (u : UInt64) (hu : hit u z = false) (a : Jobs) :
    Pending m i j z (update m (size m) (base m) (full m) ts a i j u) := by
  let v := applyTables m i j (full m) ts u
  have hv : hit v z = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact Bool.false_ne_true (hu.symm.trans ((tables_or ht u he).resolve_right hp))
  have hn : v ≠ full m := by
    intro he
    rw [he, bit_full hm hz] at hv
    contradiction
  have hpos : 0 < base m := Nat.pow_pos (by decide)
  unfold update
  dsimp only
  rw [ite_eq_right (mt beq_iff_eq.mp hn)]
  refine ⟨_,Array.mem_push.mpr (Or.inr rfl),?_,?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (Nat.mod_lt _ hpos), Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod, bit_remainder hz hm]
    exact hv

theorem startRow_keeps (h : Pending m i j z a) (n k : ℕ) :
    Pending m i j z (startRow m (size m) (base m) (full m) ts k n a) := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih => rw [startRow]; exact ih (update_keeps h _ _ _ _ _ _)

theorem startRow_puts (hm : m ≤ 20) (hz : z < m) (ht : ∀ t ∈ ts, Justified m i j z P t)
    (hp : ¬P) {n : ℕ} (hj : j < n) (a : Jobs) :
    Pending m i j z (startRow m (size m) (base m) (full m) ts i n a) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [startRow]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
    · exact startRow_keeps (update_puts hm hz ht hp 0 (Bits.zero _) a) _ _
    · exact ih hl _

theorem start_puts (hm : m ≤ 20) (hz : z < m) (ht : ∀ t ∈ ts, Justified m i j z P t)
    (hp : ¬P) {n : ℕ} (hi : i < n) (hj : j < size m) (a : Jobs) :
    Pending m i j z (start m (size m) (base m) (full m) ts n a) := by
  have keeps (k : ℕ) (b : Jobs) (h : Pending m i j z b) :
      Pending m i j z (start m (size m) (base m) (full m) ts k b) := by
    induction k generalizing b with
    | zero => exact h
    | succ k ih => rw [start]; exact ih _ (startRow_keeps h _ _)
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [start]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · exact keeps _ _ (startRow_puts hm hz ht hp hj a)
    · exact ih hl _

private theorem found {α β : Type} {xs : List α} {x : α} {f : β → α → β}
    (hx : x ∈ xs) (R : β → Prop) (init : β) (add : ∀ b, R (f b x))
    (keep : ∀ b, R b → ∀ y, R (f b y)) : R (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl|hy
    · exact fold_good (add _) (fun b hb u _ => keep b hb u)
    · exact ih hy _

theorem resume_puts (hm : m ≤ 20) (hz : z < m) (ht : ∀ t ∈ ts, Justified m i j z P t)
    (hp : ¬P) (hj : j < size m) (ha : Pending m i j z a) :
    Pending m i j z (resume m (size m) (base m) (full m) ts a) := by
  obtain ⟨x,hx,he,hb⟩ := ha
  rw [resume, ← Array.foldl_toList]
  refine found (Array.mem_def.mp hx) (Pending m i j z) _ ?_ ?_
  · intro b
    dsimp only
    have hh := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    rw [he, Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hj, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    exact update_puts hm hz ht hp _ hb b
  · intro b h y
    exact update_keeps h _ _ _ _ _ _

end UnitriangularModularDiameter.Exact.GapSearch
