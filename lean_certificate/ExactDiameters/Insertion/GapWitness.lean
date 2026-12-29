module

public import ExactDiameters.Insertion.GapMark
public import ExactDiameters.Insertion.GapSide

/-! # Each new bit certifies a pair of legal insertions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

open Insertion Bits

variable {m r k i j z : ℕ} {a b fullMask : UInt64} {xs ys : Chain}
    {P : Prop} {R C : ℕ → UInt64 → UInt64 → Prop}

theorem columns_or (hc : ys.All C)
    (witness : ∀ d p t, C d p t → d ≤ k → hit (mark m a b p t) z = true → P) (u : UInt64)
    (h : hit (columns m k fullMask a b ys u) z = true) : hit u z = true ∨ P := by
  induction ys generalizing u with
  | nil => exact Or.inl h
  | cons n d p t l ih =>
    rw [Chain.All] at hc
    rw [columns] at h
    split at h
    · exact Or.inl h
    rename_i hd
    have hh : hit (u ||| mark m a b p t) z = true ∨ P := by
      dsimp only at h
      split at h
      · exact Or.inl h
      · exact ih hc.2 _ h
    rw [union, Bool.or_eq_true] at hh
    rcases hh with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (witness _ _ _ hc.1 (le_of_not_gt hd) h)
    · exact Or.inr h

theorem rows_or (hr : xs.All R) (hc : ys.All C)
    (witness : ∀ c a b d p t, R c a b → C d p t → c+d ≤ k →
      hit (mark m a b p t) z = true → P) (u : UInt64)
    (h : hit (rows m k fullMask ys xs u) z = true) : hit u z = true ∨ P := by
  induction xs generalizing u with
  | nil => exact Or.inl h
  | cons n c a b l ih =>
    rw [Chain.All] at hr
    rw [rows] at h
    split at h
    · exact Or.inl h
    rename_i he
    have hh : hit (columns m (k-c) fullMask a b ys u) z = true ∨ P := by
      dsimp only at h
      split at h
      · exact Or.inl h
      · exact ih hr.2 _ h
    rcases hh with hz|hh
    · exact columns_or hc (fun d p t ht hd => witness c a b d p t hr.1 ht (by omega)) u hz
    · exact Or.inr hh

def Justified (m i j z : ℕ) (P : Prop) (t : Pairing) : Prop :=
  ∀ mask, hit (rows m t.budget (full m) t.cols[j]! t.rows[i]! mask) z = true →
    hit mask z = true ∨ P

theorem tables_or {ts : List Pairing} (ht : ∀ t ∈ ts, Justified m i j z P t)
    (u : UInt64) (h : hit (applyTables m i j (full m) ts u) z = true) :
    hit u z = true ∨ P := by
  induction ts generalizing u with
  | nil => exact Or.inl h
  | cons t ts ih =>
    rw [applyTables] at h
    split at h
    · exact ht t List.mem_cons_self _ h
    · rcases ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)) _ h with hz|hp
      · exact ht t List.mem_cons_self _ hz
      · exact Or.inr hp

theorem records_at {cap limit : ℕ} {src : List Basis} (hi : i < size m) :
    (records m cap limit src)[i]!.All (Stored m src i) := by
  have ha := records_safe m cap limit src
  have h : i < (records m cap limit src).size := by rwa [ha.1]
  rw [getElem!_pos (records m cap limit src) i h]
  exact ha.2 i h

variable [NeZero m] {w : Word 2} {words : List (Word 2)} {u v : Side m}

theorem table_sound (hm : m ≤ 20) (hm' : 2 ≤ m)
    (hu : code false u < size m) (hv : code true v < size m)
    (hp : RunPairings m words) (hw : w ∈ words) (hg : usable m w = true)
    (z : ZMod m) (pass : ℕ) :
    Justified m (code false u) (code true v) z.val (Attains words (entries m w) u v z)
      (table m pass (source m w)) := by
  obtain ⟨hr,hl⟩ := Bool.and_eq_true_iff.mp hg
  have hr' : rank w ≤ 10 := of_decide_eq_true hr
  have hl' : w.length ≤ 4*(m/2) := of_decide_eq_true hl
  intro mask hh
  dsimp only [table,source] at hh
  refine rows_or (records_at hu) (records_at hv) ?_ mask hh
  intro c a b d p t hc hd hcost hbit
  obtain ⟨l,hvl,hle,hlc,rfl,rfl⟩ := stored_record hm hm' hc
  obtain ⟨r,hvr,hre,hrc,rfl,rfl⟩ := stored_record hm hm' hd
  rw [mark_eq hm hr', single (by have := ZMod.val_lt z; omega)
    (by have := ZMod.val_lt (∑ k, l.vector k*r.vector k); omega), decide_eq_true_eq] at hbit
  have he := ZMod.val_injective m hbit
  rw [suffixRow_eq] at hvl
  rw [prefixColumn_eq] at hvr
  rw [← hle, ← hre, ← he]
  exact attain_pair hw (hp w hw) hvl hvr (show w.length + (l.cost+r.cost) ≤ 4*(m/2) by omega)

end UnitriangularModularDiameter.Exact.GapSearch
