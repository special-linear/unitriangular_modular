module

public import UnitriangularModularDiameter.Basic
public import Mathlib.Data.Int.ModEq

/-! # The first two superdiagonals (§1.4) -/

@[expose] public section

namespace UnitriangularModularDiameter

set_option autoImplicit false

variable {d m : ℕ}

def AdmissibleCounts (T : ℕ) (a : ℤ) : Prop :=
  a.natAbs ≤ T ∧ Int.ModEq 2 (T : ℤ) a

/-- Equations (7)–(8). The majority sign comes first. -/
def orderedLetters (c : Fin d) (T : ℕ) (a : ℤ) : Word d :=
  let η : ℤˣ := if 0 ≤ a then 1 else -1
  List.replicate ((T + a.natAbs) / 2) (c, η) ++
    List.replicate ((T - a.natAbs) / 2) (c, -η)

private theorem ordered_counts_arithmetic {T : ℕ} {a : ℤ} (h : AdmissibleCounts T a) :
    (T + a.natAbs) / 2 + (T - a.natAbs) / 2 = T ∧
      (T + a.natAbs) / 2 = (T - a.natAbs) / 2 + a.natAbs := by
  obtain ⟨habs, hmod⟩ := h
  change (T : ℤ) % 2 = a % 2 at hmod
  rcases a.natAbs_eq with ha | ha <;> omega

private theorem supportedOn_append {u v : Word d} {s : Finset (Fin d)}
    (hu : u.SupportedOn s) (hv : v.SupportedOn s) :
    Word.SupportedOn (u ++ v) s := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

private theorem supportedOn_replicate {c : Fin d} {s : Finset (Fin d)}
    (hc : c ∈ s) (n : ℕ) (ε : ℤˣ) :
    Word.SupportedOn (List.replicate n (c, ε)) s := by
  intro a ha
  rw [(List.mem_replicate.mp ha).2]
  exact hc

theorem orderedLetters_counts (c : Fin d) (T : ℕ) (a : ℤ) (_h : AdmissibleCounts T a) :
    (orderedLetters c T a).SupportedOn {c} ∧
    (orderedLetters c T a).length = T ∧ (orderedLetters c T a).netInventory c = a := by
  let P := (T + a.natAbs) / 2
  let N := (T - a.natAbs) / 2
  let η : ℤˣ := if 0 ≤ a then 1 else -1
  obtain ⟨hT, hP⟩ := ordered_counts_arithmetic _h
  have hmem : c ∈ ({c} : Finset (Fin d)) := Finset.mem_singleton_self c
  refine ⟨supportedOn_append (supportedOn_replicate hmem P η)
    (supportedOn_replicate hmem N (-η)), ?_, ?_⟩
  · simpa only [orderedLetters, List.length_append, List.length_replicate] using hT
  · change Word.netInventory (List.replicate P (c, η) ++ List.replicate N (c, -η)) c = a
    rw [Word.netInventory_append, Word.netInventory_replicate, Word.netInventory_replicate]
    have hPz : (P : ℤ) = (N : ℤ) + (a.natAbs : ℤ) := by
      exact_mod_cast hP
    by_cases ha : 0 ≤ a
    · simp [η, ha, hPz]
    · simp [η, ha, hPz, Int.ofNat_natAbs_of_nonpos (le_of_not_ge ha)]

private theorem inventories_mod_two (w : Word d) (c : Fin d) :
    Int.ModEq 2 (w.literalInventory c : ℤ) (w.netInventory c) := by
  change (w.literalInventory c : ℤ) % 2 = w.netInventory c % 2
  induction w with
  | nil => simp [Word.literalInventory, Word.netInventory, Word.project]
  | cons a w ih =>
    rw [Word.literalInventory_cons, Word.netInventory_cons]
    by_cases hc : a.1 = c
    · rcases Int.units_eq_one_or a.2 with he | he <;> simp [hc, he] <;> omega
    · simpa [hc] using ih

theorem color_list_exists_iff (c : Fin d) (T : ℕ) (a : ℤ) :
    (∃ L : Word d, L.SupportedOn {c} ∧ L.length = T ∧ L.netInventory c = a) ↔
      AdmissibleCounts T a := by
  constructor
  · rintro ⟨L, hL, hlength, hnet⟩
    have hliteral : L.literalInventory c = T := by
      rw [Word.literalInventory, L.project_eq_self_of_supported {c} hL, hlength]
    rw [← hnet, ← hliteral]
    exact ⟨L.netInventory_natAbs_le c, inventories_mod_two L c⟩
  · intro h
    exact ⟨orderedLetters c T a, orderedLetters_counts c T a h⟩

def IsInterleaving (p : Adjacent d) (L : Fin d → Word d) (w : Word d) : Prop :=
  w.SupportedOn p.colors ∧ w.project {p.first} = L p.first ∧ w.project {p.second} = L p.second

def interleavingSpanNumerator (p : Adjacent d) (T : Fin d → ℕ) (a : Fin d → ℤ) : ℕ :=
  T p.first * T p.second + (a p.first * a p.second).natAbs

private def AdjacentSwap (u v : Word d) : Prop :=
  ∃ (l r : Word d) (a b : Fin d × ℤˣ),
    a.1 ≠ b.1 ∧ u = l ++ (a :: b :: r) ∧ v = l ++ (b :: a :: r)

private abbrev SwapPath (u v : Word d) : Prop := Relation.ReflTransGen AdjacentSwap u v

private theorem swap_path_append_left (l : Word d) {u v : Word d} (h : SwapPath u v) :
    SwapPath (l ++ u) (l ++ v) := by
  refine Relation.ReflTransGen.lift (fun w : Word d => l ++ w) ?_ _ _ h
  rintro _ _ ⟨pre, r, a, b, hab, rfl, rfl⟩
  exact ⟨l ++ pre, r, a, b, hab, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

private theorem swap_path_append_right (r : Word d) {u v : Word d} (h : SwapPath u v) :
    SwapPath (u ++ r) (v ++ r) := by
  refine Relation.ReflTransGen.lift (fun w : Word d => w ++ r) ?_ _ _ h
  rintro _ _ ⟨l, post, a, b, hab, rfl, rfl⟩
  exact ⟨l, post ++ r, a, b, hab, by simp only [List.append_assoc, List.cons_append],
    by simp only [List.append_assoc, List.cons_append]⟩

private theorem swap_letter_across (a : Fin d × ℤˣ) (v : Word d)
    (h : ∀ b ∈ v, a.1 ≠ b.1) : SwapPath (a :: v) (v ++ [a]) := by
  induction v with
  | nil => exact .refl
  | cons b v ih =>
    have hstep : AdjacentSwap (a :: b :: v) (b :: a :: v) :=
      ⟨[], v, a, b, h b (List.mem_cons_self ..), rfl, rfl⟩
    have hrest := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    exact (Relation.ReflTransGen.single hstep).trans (swap_path_append_left [b] hrest)

private theorem swap_blocks (u v : Word d) (h : ∀ a ∈ u, ∀ b ∈ v, a.1 ≠ b.1) :
    SwapPath (u ++ v) (v ++ u) := by
  induction u with
  | nil => simpa only [List.nil_append, List.append_nil] using (Relation.ReflTransGen.refl :
      SwapPath v v)
  | cons a u ih =>
    have htail := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hhead := swap_letter_across a v (h a (List.mem_cons_self ..))
    have hfirst : SwapPath ((a :: u) ++ v) (a :: (v ++ u)) := swap_path_append_left [a] htail
    refine hfirst.trans ?_
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
      swap_path_append_right u hhead

private theorem swap_path_reverse {u v : Word d} (h : SwapPath u v) : SwapPath v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨l, r, a, b, hab, rfl, rfl⟩ := hstep
    have hs : AdjacentSwap (l ++ (b :: a :: r)) (l ++ (a :: b :: r)) :=
      ⟨l, r, b, a, hab.symm, rfl, rfl⟩
    exact (Relation.ReflTransGen.single hs).trans ih

private theorem swap_preserves_interleaving (p : Adjacent d) (L : Fin d → Word d)
    {u v : Word d} (h : SwapPath u v) (hu : IsInterleaving p L u) : IsInterleaving p L v := by
  induction h with
  | refl => exact hu
  | tail _ hstep ih =>
    obtain ⟨l, r, a, b, hab, rfl, rfl⟩ := hstep
    have hproj (c : Fin d) : Word.project (l ++ (b :: a :: r)) {c} =
        Word.project (l ++ (a :: b :: r)) {c} := by
      simp only [Word.project_append, Word.project_cons, Finset.mem_singleton]
      by_cases ha : a.1 = c
      · have hb : b.1 ≠ c := fun he => hab (ha.trans he.symm)
        simp [ha, hb]
      · by_cases hb : b.1 = c <;> simp [ha, hb]
    have hperm : List.Perm (l ++ (b :: a :: r)) (l ++ (a :: b :: r)) :=
      (List.Perm.swap a b r).append_left l
    exact ⟨fun x hx => ih.1 x (hperm.mem_iff.mp hx), (hproj _).trans ih.2.1,
      (hproj _).trans ih.2.2⟩

private theorem score_two (p : Adjacent d) (a b : Fin d × ℤˣ) :
    Word.pairInventory [a, b] p =
      if a.1 = p.first ∧ b.1 = p.second then (a.2 : ℤ) * (b.2 : ℤ) else 0 := by
  have hn : Word.netInventory ([] : Word d) p.second = 0 := rfl
  have hp : Word.pairInventory ([] : Word d) p = 0 := by simp [Word.pairInventory]
  by_cases ha : a.1 = p.first <;> by_cases hb : b.1 = p.second <;>
    simp [Word.pairInventory_cons, Word.netInventory_cons, hn, hp, ha, hb]

private theorem swap_score_le (p : Adjacent d) {u v : Word d} (h : AdjacentSwap u v) :
    v.pairInventory p ≤ u.pairInventory p + 1 := by
  obtain ⟨l, r, a, b, _, rfl, rfl⟩ := h
  have hnet (c : Fin d) : Word.netInventory [a, b] c = Word.netInventory [b, a] c := by
    simp only [Word.netInventory_cons]
    ring
  have hdelta : Word.pairInventory (l ++ ([b, a] ++ r)) p -
      Word.pairInventory (l ++ ([a, b] ++ r)) p =
      Word.pairInventory [b, a] p - Word.pairInventory [a, b] p := by
    simp only [Word.pairInventory_append, Word.netInventory_append, hnet]
    ring
  have hunit : -1 ≤ (a.2 : ℤ) * (b.2 : ℤ) ∧ (a.2 : ℤ) * (b.2 : ℤ) ≤ 1 := by
    rcases Int.units_eq_one_or a.2 with ha | ha <;>
      rcases Int.units_eq_one_or b.2 with hb | hb <;> norm_num [ha, hb]
  rw [score_two, score_two, mul_comm (b.2 : ℤ) (a.2 : ℤ)] at hdelta
  simp only [List.cons_append, List.nil_append] at hdelta
  by_cases hab : a.1 = p.first ∧ b.1 = p.second <;>
    by_cases hba : b.1 = p.first ∧ a.1 = p.second <;>
    simp [hab, hba] at hdelta <;> omega

private theorem score_intermediate (p : Adjacent d) {u v : Word d} (h : SwapPath u v)
    (z : ℤ) (hl : u.pairInventory p ≤ z) (hh : z ≤ v.pairInventory p) :
    ∃ w : Word d, SwapPath u w ∧ w.pairInventory p = z := by
  revert hh
  induction h with
  | refl => exact fun hh => ⟨u, .refl, le_antisymm hl hh⟩
  | @tail mid last hprev hstep ih =>
    intro hh
    by_cases hm : z ≤ mid.pairInventory p
    · exact ih hm
    · refine ⟨last, .tail hprev hstep, ?_⟩
      have hbound := swap_score_le p hstep
      omega

/-- Lemma 7. The interval includes both endpoints. -/
theorem lemma7 (p : Adjacent d) (T : Fin d → ℕ) (a : Fin d → ℤ)
    (_hFirst : AdmissibleCounts (T p.first) (a p.first))
    (_hSecond : AdmissibleCounts (T p.second) (a p.second)) :
    ∃ low : ℤ,
      ∀ z ∈ Set.Icc low (low + (interleavingSpanNumerator p T a / 2 : ℕ)),
        ∃ w : Word d,
          IsInterleaving p (fun c => orderedLetters c (T c) (a c)) w ∧
            w.pairInventory p = z := by
  let P (c : Fin d) := (T c + (a c).natAbs) / 2
  let N (c : Fin d) := (T c - (a c).natAbs) / 2
  let η (c : Fin d) : ℤˣ := if 0 ≤ a c then 1 else -1
  let Xp : Word d := List.replicate (P p.first) (p.first, η p.first)
  let Xn : Word d := List.replicate (N p.first) (p.first, -η p.first)
  let Yp : Word d := List.replicate (P p.second) (p.second, η p.second)
  let Yn : Word d := List.replicate (N p.second) (p.second, -η p.second)
  let w₁ : Word d := Xp ++ Yp ++ Xn ++ Yn
  let w₂ : Word d := Yp ++ Xp ++ Yn ++ Xn
  have hne := p.first_ne_second
  have hx : p.first ∈ p.colors := by simp [Adjacent.colors]
  have hy : p.second ∈ p.colors := by simp [Adjacent.colors]
  have hw₁ : IsInterleaving p (fun c => orderedLetters c (T c) (a c)) w₁ := by
    refine ⟨supportedOn_append (supportedOn_append (supportedOn_append
      (supportedOn_replicate hx _ _) (supportedOn_replicate hy _ _))
      (supportedOn_replicate hx _ _)) (supportedOn_replicate hy _ _), ?_, ?_⟩
    all_goals simp [w₁, Xp, Xn, Yp, Yn, Word.project_append, Word.project_replicate,
      orderedLetters, P, N, η, hne, hne.symm]
  have hswap (s t : ℕ) (e f : ℤˣ) :
      SwapPath (List.replicate s (p.first, e) ++ List.replicate t (p.second, f))
        (List.replicate t (p.second, f) ++ List.replicate s (p.first, e)) := by
    apply swap_blocks
    intro x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hne
  have hpath : SwapPath w₁ w₂ := by
    have hfirst := swap_path_append_right Yn (swap_path_append_right Xn
      (hswap (P p.first) (P p.second) (η p.first) (η p.second)))
    have hsecond := swap_path_append_left (Yp ++ Xp)
      (hswap (N p.first) (N p.second) (-η p.first) (-η p.second))
    refine hfirst.trans ?_
    simpa only [w₂, Xn, Yn, List.append_assoc] using hsecond
  have hw₂ := swap_preserves_interleaving p _ hpath hw₁
  let span := P p.first * P p.second + N p.first * N p.second
  have hwidth : interleavingSpanNumerator p T a = 2 * span := by
    obtain ⟨hxf, hxp⟩ := ordered_counts_arithmetic _hFirst
    obtain ⟨hyf, hyp⟩ := ordered_counts_arithmetic _hSecond
    change P p.first + N p.first = T p.first at hxf
    change P p.second + N p.second = T p.second at hyf
    change P p.first = N p.first + (a p.first).natAbs at hxp
    change P p.second = N p.second + (a p.second).natAbs at hyp
    change T p.first * T p.second + (a p.first * a p.second).natAbs =
      2 * (P p.first * P p.second + N p.first * N p.second)
    rw [Int.natAbs_mul, ← hxf, ← hyf, hxp, hyp]
    ring
  have hdelta : w₁.pairInventory p - w₂.pairInventory p =
      (span : ℤ) * ((η p.first : ℤ) * (η p.second : ℤ)) := by
    simp [w₁, w₂, Xp, Xn, Yp, Yn, span, Word.pairInventory_append,
      Word.pairInventory_replicate, Word.netInventory_append, Word.netInventory_replicate,
      hne, hne.symm]
    ring
  have hhalf : interleavingSpanNumerator p T a / 2 = span := by omega
  rw [hhalf]
  have hinterval {u v : Word d}
      (hu : IsInterleaving p (fun c => orderedLetters c (T c) (a c)) u)
      (h : SwapPath u v) (hv : v.pairInventory p = u.pairInventory p + (span : ℤ)) :
      ∃ low : ℤ, ∀ z ∈ Set.Icc low (low + (span : ℤ)), ∃ w : Word d,
        IsInterleaving p (fun c => orderedLetters c (T c) (a c)) w ∧
          w.pairInventory p = z := by
    refine ⟨u.pairInventory p, fun z hz => ?_⟩
    obtain ⟨w, hw, he⟩ := score_intermediate p h z hz.1 (hv.symm ▸ hz.2)
    exact ⟨w, swap_preserves_interleaving p _ hw hu, he⟩
  rcases Int.units_eq_one_or (η p.first * η p.second) with h | h
  · have hs : (η p.first : ℤ) * (η p.second : ℤ) = 1 :=
      congrArg (fun e : ℤˣ => (e : ℤ)) h
    simp only [hs, mul_one] at hdelta
    exact hinterval hw₂ (swap_path_reverse hpath) (by omega)
  · have hs : (η p.first : ℤ) * (η p.second : ℤ) = -1 :=
      congrArg (fun e : ℤˣ => (e : ℤ)) h
    simp only [hs, mul_neg, mul_one] at hdelta
    exact hinterval hw₁ hpath (by omega)

theorem lemma7_mod (p : Adjacent d) (T : Fin d → ℕ) (a : Fin d → ℤ) (_hm : 0 < m)
    (_hFirst : AdmissibleCounts (T p.first) (a p.first))
    (_hSecond : AdmissibleCounts (T p.second) (a p.second))
    (_hSpan : 2 * (m - 1) ≤ interleavingSpanNumerator p T a) (b : ZMod m) :
    ∃ w : Word d,
      IsInterleaving p (fun c => orderedLetters c (T c) (a c)) w ∧
        (w.pairInventory p : ZMod m) = b := by
  let _ : NeZero m := ⟨Nat.ne_of_gt _hm⟩
  obtain ⟨low, hlow⟩ := lemma7 p T a _hFirst _hSecond
  let offset := (b - (low : ZMod m)).val
  have hoffset : offset < m := ZMod.val_lt _
  have hwidth : offset ≤ interleavingSpanNumerator p T a / 2 := by omega
  have hz : low + (offset : ℤ) ∈
      Set.Icc low (low + (interleavingSpanNumerator p T a / 2 : ℕ)) := by
    have hz' : (offset : ℤ) ≤ (interleavingSpanNumerator p T a / 2 : ℕ) := by exact_mod_cast hwidth
    exact ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), by omega⟩
  obtain ⟨w, hw, hvalue⟩ := hlow _ hz
  refine ⟨w, hw, ?_⟩
  rw [hvalue, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

private theorem supportedOn_cons {a : Fin d × ℤˣ} {w : Word d} {s : Finset (Fin d)} :
    Word.SupportedOn (a :: w) s ↔ a.1 ∈ s ∧ w.SupportedOn s := by
  constructor
  · intro h
    exact ⟨h a (List.mem_cons_self ..), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  · rintro ⟨ha, hw⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hw b hb

private theorem project_of_projection {w z : Word d} {s t : Finset (Fin d)}
    (h : w.project s = z) (ht : t ⊆ s) : w.project t = z.project t := by
  rw [← h, Word.project_project, Finset.inter_eq_right.mpr ht]

/-- Merge two words by preserving their common subword and inserting the other letters
in the gaps before, between, and after the common occurrences. -/
private theorem glue_words (s t : Finset (Fin d)) (u v : Word d)
    (hu : u.SupportedOn s) (hv : v.SupportedOn t)
    (h : u.project (s ∩ t) = v.project (s ∩ t)) :
    ∃ w : Word d, w.SupportedOn (s ∪ t) ∧ w.project s = u ∧ w.project t = v := by
  cases huForm : u with
  | nil =>
    rw [huForm] at h
    have hvself := Word.project_eq_self_of_supported v t hv
    refine ⟨v, fun a ha => Finset.mem_union.mpr (Or.inr (hv a ha)), ?_, hvself⟩
    calc
      v.project s = (v.project t).project s := by rw [hvself]
      _ = [] := by rw [Word.project_project, Finset.inter_comm, ← h]; rfl
  | cons a u =>
    rw [huForm] at hu h
    cases hvForm : v with
    | nil =>
      rw [hvForm] at h
      have huself := Word.project_eq_self_of_supported (a :: u) s hu
      refine ⟨a :: u, fun a ha => Finset.mem_union.mpr (Or.inl (hu a ha)), huself, ?_⟩
      calc
        Word.project (a :: u) t = (Word.project (a :: u) s).project t := by rw [huself]
        _ = [] := by rw [Word.project_project, h]; rfl
    | cons b v =>
      rw [hvForm] at hv h
      obtain ⟨has, hus⟩ := supportedOn_cons.mp hu
      obtain ⟨hbt, hvt⟩ := supportedOn_cons.mp hv
      by_cases hat : a.1 ∈ t
      · by_cases hbs : b.1 ∈ s
        · have hcons : a :: Word.project u (s ∩ t) = b :: Word.project v (s ∩ t) := by
            simpa [Word.project_cons, Finset.mem_inter, has, hat, hbs, hbt] using h
          obtain ⟨hab, hrest⟩ := List.cons.inj hcons
          subst b
          obtain ⟨w, hw, hws, hwt⟩ := glue_words s t u v hus hvt hrest
          exact ⟨a :: w, supportedOn_cons.mpr ⟨Finset.mem_union.mpr (Or.inl has), hw⟩,
            by simp [Word.project_cons, has, hws], by simp [Word.project_cons, hat, hwt]⟩
        · have hrest : Word.project (a :: u) (s ∩ t) = Word.project v (s ∩ t) := by
            simpa [Word.project_cons, Finset.mem_inter, hbs] using h
          obtain ⟨w, hw, hws, hwt⟩ := glue_words s t (a :: u) v hu hvt hrest
          exact ⟨b :: w, supportedOn_cons.mpr ⟨Finset.mem_union.mpr (Or.inr hbt), hw⟩,
            by simp [Word.project_cons, hbs, hws], by simp [Word.project_cons, hbt, hwt]⟩
      · have hrest : Word.project u (s ∩ t) = Word.project (b :: v) (s ∩ t) := by
          simpa [Word.project_cons, Finset.mem_inter, hat] using h
        obtain ⟨w, hw, hws, hwt⟩ := glue_words s t u (b :: v) hus hv hrest
        exact ⟨a :: w, supportedOn_cons.mpr ⟨Finset.mem_union.mpr (Or.inl has), hw⟩,
          by simp [Word.project_cons, has, hws], by simp [Word.project_cons, hat, hwt]⟩
termination_by u.length + v.length
decreasing_by all_goals simp_wf; simp only [huForm, hvForm, List.length_cons]; omega

private def initialColors (d n : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun c => c.val < n

private theorem mem_initialColors (n : ℕ) (c : Fin d) :
    c ∈ initialColors d n ↔ c.val < n := by
  simp [initialColors]

/-- Lemma 8. Every adjacent projection can be realized simultaneously. -/
theorem lemma8 (L : Fin d → Word d) (W : Adjacent d → Word d)
    (_hL : ∀ c, (L c).SupportedOn {c}) (_hW : ∀ p, IsInterleaving p L (W p)) :
    ∃ w : Word d, (∀ c, w.project {c} = L c) ∧ ∀ p, w.project p.colors = W p := by
  have hprefix (n : ℕ) : n ≤ d → ∃ w : Word d, w.SupportedOn (initialColors d n) ∧
      (∀ c : Fin d, c.val < n → w.project {c} = L c) ∧
        (∀ p : Adjacent d, p.second.val < n → w.project p.colors = W p) := by
    induction n with
    | zero =>
      intro _
      exact ⟨[], by simp [Word.SupportedOn], fun c hc => (Nat.not_lt_zero c.val hc).elim,
        fun p hp => (Nat.not_lt_zero p.second.val hp).elim⟩
    | succ n ih =>
      intro hn
      rcases eq_or_ne n 0 with rfl | hn₀
      · let c : Fin d := ⟨0, by omega⟩
        refine ⟨L c, ?_, ?_, ?_⟩
        · intro a ha
          have h : a.1 = c := Finset.mem_singleton.mp (_hL c a ha)
          rw [h, mem_initialColors]
          exact Nat.zero_lt_one
        · intro i hi
          have h : i = c := Fin.ext (by change i.val = 0; omega)
          rw [h]
          exact (L c).project_eq_self_of_supported _ (_hL c)
        · intro p hp
          change p.val.val + 1 < 1 at hp
          omega
      · obtain ⟨w, hw, hwSingle, hwPairs⟩ := ih (by omega)
        let p : Adjacent d := ⟨⟨n - 1, by omega⟩, by change n - 1 + 1 < d; omega⟩
        have hf : p.first.val = n - 1 := rfl
        have hs : p.second.val = n := by change n - 1 + 1 = n; omega
        have hIntersection : initialColors d n ∩ p.colors = {p.first} := by
          ext i
          simp only [Finset.mem_inter, mem_initialColors, Adjacent.colors, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hi, h | h⟩
            · exact h
            · rw [h, hs] at hi
              omega
          · intro h
            subst i
            exact ⟨by omega, Or.inl rfl⟩
        have hUnion : initialColors d n ∪ p.colors = initialColors d (n + 1) := by
          ext i
          simp only [Finset.mem_union, mem_initialColors, Adjacent.colors, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro (hi | hi | hi)
            · omega
            · rw [hi, hf]
              omega
            · rw [hi, hs]
              omega
          · intro hi
            by_cases h : i.val < n
            · exact Or.inl h
            · exact Or.inr (Or.inr (Fin.ext (by omega)))
        have hAgree : w.project (initialColors d n ∩ p.colors) =
            (W p).project (initialColors d n ∩ p.colors) := by
          rw [hIntersection, hwSingle p.first (by omega), (_hW p).2.1]
        obtain ⟨w', hw', hOld, hNew⟩ := glue_words (initialColors d n) p.colors w (W p)
          hw (_hW p).1 hAgree
        rw [hUnion] at hw'
        refine ⟨w', hw', ?_, ?_⟩
        · intro i hi
          by_cases h : i.val < n
          · have hsubset : {i} ⊆ initialColors d n :=
              Finset.singleton_subset_iff.mpr ((mem_initialColors n i).mpr h)
            exact (project_of_projection hOld hsubset).trans (hwSingle i h)
          · have heq : i = p.second := Fin.ext (by omega)
            subst i
            have hsubset : {p.second} ⊆ p.colors :=
              Finset.singleton_subset_iff.mpr (by simp [Adjacent.colors])
            exact (project_of_projection hNew hsubset).trans (_hW p).2.2
        · intro q hq
          by_cases h : q.second.val < n
          · have hsubset : q.colors ⊆ initialColors d n := by
              intro i hi
              rw [mem_initialColors]
              simp only [Adjacent.colors, Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · have hq' : q.second.val = q.first.val + 1 := rfl
                omega
              · exact h
            exact (project_of_projection hOld hsubset).trans (hwPairs q h)
          · have hqv : q.second.val = q.val.val + 1 := rfl
            have heq : q = p := by
              apply Subtype.ext
              apply Fin.ext
              change q.val.val = n - 1
              omega
            simpa only [heq] using hNew
  obtain ⟨w, _, hSingle, hPairs⟩ := hprefix d le_rfl
  exact ⟨w, fun c => hSingle c c.isLt, fun p => hPairs p p.second.isLt⟩

private theorem pairInventory_project (w : Word d) (p : Adjacent d) :
    (w.project p.colors).pairInventory p = w.pairInventory p := by
  have hfirst : p.first ∈ p.colors := by simp [Adjacent.colors]
  have hsecond : {p.second} ⊆ p.colors :=
    Finset.singleton_subset_iff.mpr (by simp [Adjacent.colors])
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hnet : Word.netInventory (Word.project w p.colors) p.second =
        Word.netInventory w p.second := by
      rw [Word.netInventory, Word.netInventory, Word.project_project, Finset.inter_eq_right.mpr hsecond]
    rw [Word.project_cons, Word.pairInventory_cons]
    by_cases ha : a.1 ∈ p.colors
    · rw [ite_eq_left ha, Word.pairInventory_cons, hnet, ih]
    · have h : a.1 ≠ p.first := fun h => ha (h ▸ hfirst)
      rw [ite_eq_right ha, ih, ite_eq_right h, zero_add]

/-- Corollary 3. Prescribe inventories and all second-superdiagonal entries. -/
theorem corollary3 (T : Fin d → ℕ) (a : Fin d → ℤ) (_hm : 0 < m)
    (_hCounts : ∀ c, AdmissibleCounts (T c) (a c))
    (_hSpan : ∀ p, 2 * (m - 1) ≤ interleavingSpanNumerator p T a)
    (b : Adjacent d → ZMod m) :
    ∃ w : Word d,
      w.literalInventory = T ∧ w.netInventory = a ∧ secondSuperdiagonal (w.eval m) = b := by
  let L (c : Fin d) := orderedLetters c (T c) (a c)
  have hL (c : Fin d) := orderedLetters_counts c (T c) (a c) (_hCounts c)
  have hw (p : Adjacent d) : ∃ w : Word d, IsInterleaving p L w ∧
      (w.pairInventory p : ZMod m) = b p :=
    lemma7_mod p T a _hm (_hCounts p.first) (_hCounts p.second) (_hSpan p) (b p)
  choose W hW hValue using hw
  obtain ⟨w, hSingle, hPair⟩ := lemma8 L W (fun c => (hL c).1) hW
  refine ⟨w, ?_, ?_, ?_⟩
  · funext c
    rw [Word.literalInventory, hSingle c]
    exact (hL c).2.1
  · funext c
    have hc : (L c).project {c} = L c := (L c).project_eq_self_of_supported _ (hL c).1
    have heq : w.netInventory c = (L c).netInventory c := by
      simp only [Word.netInventory, hSingle c, hc]
    exact heq.trans (hL c).2.2
  · funext p
    rw [secondSuperdiagonal_word, ← pairInventory_project w p, hPair p]
    exact hValue p

theorem first_two_superdiagonals_mul (g h : Unitriangular d m) :
    (∀ c, firstSuperdiagonal (g * h) c = firstSuperdiagonal g c + firstSuperdiagonal h c) ∧
    ∀ p, secondSuperdiagonal (g * h) p =
      secondSuperdiagonal h p + firstSuperdiagonal g p.first * firstSuperdiagonal h p.second +
        secondSuperdiagonal g p := by
  refine ⟨firstSuperdiagonal_mul g h, fun p => ?_⟩
  let i := p.root.row
  let k := p.first.succ
  let j := p.root.col
  have hi : i.val = p.val.val := rfl
  have hk : k.val = p.val.val + 1 := rfl
  have hj : j.val = p.val.val + 2 := rfl
  have hik : i ≠ k := by
    intro hEq
    have := congrArg Fin.val hEq
    omega
  have hij : i ≠ j := by
    intro hEq
    have := congrArg Fin.val hEq
    omega
  have hkj : k ≠ j := by
    intro hEq
    have := congrArg Fin.val hEq
    omega
  have hinter : Finset.Icc i j = {i, k, j} := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    change (i.val ≤ a.val ∧ a.val ≤ j.val) ↔ a = i ∨ a = k ∨ a = j
    constructor
    · intro h
      have hEq : a.val = i.val ∨ a.val = k.val ∨ a.val = j.val := by omega
      rcases hEq with hEq | hEq | hEq
      · exact Or.inl (Fin.ext hEq)
      · exact Or.inr (Or.inl (Fin.ext hEq))
      · exact Or.inr (Or.inr (Fin.ext hEq))
    · rintro (rfl | rfl | rfl) <;> omega
  have hkLeft : matrix g i k = firstSuperdiagonal g p.first := rfl
  have hkRight : matrix h k j = firstSuperdiagonal h p.second := by
    change matrix h p.first.succ p.second.succ = matrix h p.second.castSucc p.second.succ
    rw [show p.first.succ = p.second.castSucc from Fin.ext rfl]
  change matrix (g * h) i j = matrix h i j +
    firstSuperdiagonal g p.first * firstSuperdiagonal h p.second + matrix g i j
  rw [matrix_mul_entry_Icc, hinter, Finset.sum_insert (by simp [hik, hij]),
    Finset.sum_insert (by simpa using hkj), Finset.sum_singleton, matrix_diagonal, matrix_diagonal,
    one_mul, mul_one, hkLeft, hkRight, add_assoc]

private theorem height_three_iff_zero_superdiagonals (g : Unitriangular d m) :
    g ∈ heightSubgroup d m 3 ↔
      (∀ c, firstSuperdiagonal g c = 0) ∧ ∀ p, secondSuperdiagonal g p = 0 := by
  rw [mem_heightSubgroup_iff]
  constructor
  · intro h
    constructor
    · intro c
      have hne : c.castSucc ≠ c.succ := by
        intro hEq
        have hval := congrArg Fin.val hEq
        change c.val = c.val + 1 at hval
        omega
      have hgap : ¬ (c.castSucc < c.succ ∧ 3 ≤ c.succ.val - c.castSucc.val) := by
        intro h'
        have hgap' : 3 ≤ c.val + 1 - c.val := h'.2
        omega
      exact (h _ _ hgap).trans (Matrix.one_apply_ne hne)
    · intro p
      have hgap : ¬ (p.root.row < p.root.col ∧ 3 ≤ p.root.col.val - p.root.row.val) := by
        intro h'
        have hgap' : 3 ≤ p.val.val + 2 - p.val.val := h'.2
        omega
      exact (h _ _ hgap).trans (Matrix.one_apply_ne (ne_of_lt p.root.property))
  · rintro ⟨hfirst, hsecond⟩ i j hj
    by_cases hne : i = j
    · subst j
      simp [matrix_diagonal]
    rw [Matrix.one_apply_ne hne]
    by_cases hlo : j < i
    · exact matrix_of_lt g hlo
    have hij : i < j := lt_of_le_of_ne (le_of_not_gt hlo) hne
    have hij' : i.val < j.val := hij
    have hgap : ¬ 3 ≤ j.val - i.val := fun hk => hj ⟨hij, hk⟩
    let c : Fin d := ⟨i.val, by have := j.isLt; omega⟩
    have hi : i = c.castSucc := Fin.ext rfl
    have hs : j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
    rcases hs with hs | hs
    · have hj' : j = c.succ := Fin.ext hs
      rw [hi, hj']
      exact hfirst c
    · let p : Adjacent d := ⟨c, by
        change i.val + 1 < d
        have := j.isLt
        omega⟩
      have hi' : i = p.root.row := Fin.ext rfl
      have hj' : j = p.root.col := Fin.ext hs
      rw [hi', hj']
      exact hsecond p

theorem equal_first_two_superdiagonals_iff (g h : Unitriangular d m) :
    (firstSuperdiagonal g = firstSuperdiagonal h ∧
        secondSuperdiagonal g = secondSuperdiagonal h) ↔
      g * h⁻¹ ∈ heightSubgroup d m 3 := by
  let f := g * h⁻¹
  have hmul : f * h = g := by simp [f, mul_assoc]
  change (_ ∧ _) ↔ f ∈ heightSubgroup d m 3
  rw [height_three_iff_zero_superdiagonals]
  constructor
  · rintro ⟨hfirst, hsecond⟩
    have hz (c : Fin d) : firstSuperdiagonal f c = 0 := by
      have hsum := (first_two_superdiagonals_mul f h).1 c
      rw [hmul, hfirst] at hsum
      exact add_right_cancel (by simpa only [zero_add] using hsum.symm)
    refine ⟨hz, fun p => ?_⟩
    have hsum := (first_two_superdiagonals_mul f h).2 p
    rw [hmul, hsecond, hz, zero_mul, add_zero] at hsum
    exact add_left_cancel (by simpa only [add_zero] using hsum.symm)
  · rintro ⟨hfirst, hsecond⟩
    constructor
    · funext c
      rw [← hmul, (first_two_superdiagonals_mul f h).1, hfirst, zero_add]
    · funext p
      rw [← hmul, (first_two_superdiagonals_mul f h).2, hfirst, zero_mul, add_zero,
        hsecond, add_zero]

end UnitriangularModularDiameter
