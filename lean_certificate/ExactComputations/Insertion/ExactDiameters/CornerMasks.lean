module

public import ExactDiameters.InsertionRecords

/-! # Checking all corner residues for a pair of outer triples

A table for one middle word stores insertion records by their side
entries. The union of the corner masks can use any number of tables,
with independent choices of factorization and record lists. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m : ℕ}

def unionBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: xs => f a ||| unionBits f xs

private theorem bit_of_union {α : Type} {f : α → ℕ} {l : List α} {i : ℕ}
    (h : (unionBits f l).testBit i = true) : ∃ a ∈ l, (f a).testBit i = true := by
  induction l with
  | nil => simp [unionBits] at h
  | cons a xs ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha|hs
    · exact ⟨a,List.mem_cons_self,ha⟩
    obtain ⟨b,hb,ht⟩ := ih hs
    exact ⟨b,List.mem_cons_of_mem _ hb,ht⟩

structure Table (m : ℕ) where
  word : Word 2
  rank : ℕ
  left : Features word m rank
  right : Features word m rank
  rows : Side m → List (Record m rank)
  columns : Side m → List (Record m rank)

namespace Table

structure Sound (t : Table m) (words : List (Word 2)) (x : Middle m) : Prop where
  member : t.word ∈ words
  middle : entries m t.word = x
  pairing : PairsCorrectly t.left t.right
  rows : ∀ u, ∀ p ∈ t.rows u, p.side = u ∧ Record.Valid (rowFeatures m t.word) t.left p
  columns : ∀ v, ∀ p ∈ t.columns v, p.side = v ∧ Record.Valid (colFeatures m t.word) t.right p

def mark (t : Table m) (p s : Record m t.rank) : ℕ :=
  if t.word.length + (p.cost + s.cost) ≤ 4*q m then
    2 ^ (∑ k, p.vector k * s.vector k).val
  else 0

def mask (t : Table m) (u v : Side m) : ℕ :=
  unionBits (fun p => unionBits (t.mark p) (t.columns v)) (t.rows u)

theorem Sound.attain [NeZero m] {t : Table m} {words : List (Word 2)} {x : Middle m}
    (h : t.Sound words x) {u v : Side m} {z : ZMod m}
    (hz : (t.mask u v).testBit z.val = true) : Attains words x u v z := by
  unfold mask at hz
  obtain ⟨p,hp,hs⟩ := bit_of_union hz
  obtain ⟨s,hs,hb⟩ := bit_of_union hs
  obtain ⟨hu,ha⟩ := h.rows u p hp
  obtain ⟨hv,hc⟩ := h.columns v s hs
  unfold mark at hb
  split at hb
  · rename_i hcost
    have he : (∑ k, p.vector k * s.vector k) = z := by
      apply ZMod.val_injective
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
      exact hb
    rw [← h.middle, ← hu, ← hv, ← he]
    exact attain_pair h.member h.pairing ha hc hcost
  · simp at hb

end Table

/-- The zero corner with only adjacent outer entries can be supplied
independently, without reserving any space in the tables. -/
def cornerMask (tables : List (Table m)) (u v : Side m) : ℕ :=
  (if u 1 = 0 ∧ u 2 = 0 ∧ v 0 = 0 ∧ v 1 = 0 then 1 else 0) |||
    unionBits (fun t => t.mask u v) tables

def FullMasks (m : ℕ) (words : List (Word 2)) : Prop :=
  ∀ x : Middle m, ordered x → ∃ tables : List (Table m),
    (∀ t ∈ tables, t.Sound words x) ∧
    ∀ u v, Canonical u → Canonical v → cornerMask tables u v = 2^m - 1

theorem remaining_of_masks [NeZero m] {words : List (Word 2)} (h : FullMasks m words) :
    Remaining m words := by
  intro x hx u v hu hv z hn
  obtain ⟨tables,hs,hf⟩ := h x hx
  have hb : (cornerMask tables u v).testBit z.val = true := by
    rw [hf u v hu hv, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (ZMod.val_lt z)
  rw [cornerMask, Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with ha|ha
  · split at ha
    · rename_i he
      obtain ⟨h1,h2,h3,h4⟩ := he
      have hz : z = 0 := by
        apply ZMod.val_injective
        rw [show (1 : ℕ) = 2^0 from rfl, Nat.testBit_two_pow] at ha
        simpa [eq_comm] using ha
      exact (hn ⟨h1,h2,h3,h4,hz⟩).elim
    · simp at ha
  obtain ⟨t,ht,ht'⟩ := bit_of_union ha
  exact (hs t ht).attain ht'

end UnitriangularModularDiameter.Exact.Insertion
