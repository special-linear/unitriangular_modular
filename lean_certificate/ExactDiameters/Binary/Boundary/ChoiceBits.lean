module

public import BinaryFamilies

/-! # An admissible pair survives all three tests on its family -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Families

variable {α β : Type} {t i : Nat} {m : Rule α} {l : List (Packet α)}
    {ls : Grouped α} {p : Packet α} {r : α × List α} {x : α}
    {back : W} {pull push : W → W} {f : α → α → Bool}

private theorem numbered (hr : r ∈ ls) (j : Nat) :
    ∃ k, (⟨r.1,k,r.2⟩ : Packet α) ∈ number j ls := by
  induction ls generalizing j with
  | nil => exact False.elim (List.not_mem_nil hr)
  | cons a ls ih =>
    rcases List.mem_cons.mp hr with he|hr
    · subst a
      exact ⟨j,List.mem_cons_self⟩
    obtain ⟨k,hk⟩ := ih hr (j+1)
    exact ⟨k,List.mem_cons_of_mem _ hk⟩

private theorem bit_of_mem {u : β → Bool} {s : β → Nat} {b : β} {bs : List β}
    (h : b ∈ bs) (hu : u b = true) : (bits u s bs).testBit (s b) = true := by
  suffices hs : ∀ a : Nat, a.testBit (s b) = true ∨ b ∈ bs →
      (bs.foldl (fun y x => if u x then y ||| (1 <<< s x) else y) a).testBit (s b) = true from
    hs 0 (.inr h)
  clear h
  induction bs with
  | nil => intro a ha; exact ha.resolve_right List.not_mem_nil
  | cons c bs ih =>
    intro a ha
    rw [List.foldl_cons]
    apply ih
    rcases ha with ha|hc
    · left
      split
      · rw [Nat.testBit_or,ha,Bool.true_or]
      · exact ha
    rcases List.mem_cons.mp hc with he|hc
    · subst c
      left
      rw [ite_eq_left hu, Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_self,
        Bool.or_true]
    exact .inr hc

private theorem nonzero {n : Nat} (h : n.testBit i = true) : (n == 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  rw [eq_of_beq he] at h
  simp at h

private theorem read_at {γ : Type} [Inhabited γ] {n : Nat} (g : Fin n → γ)
    {w : W} (hw : w.toNat < n) :
    (Array.ofFn g)[w.toNat]! = g ⟨_,hw⟩ := by
  simp [getElem!_pos,hw]

private theorem at_switch {g : α → W → W} {z : W} (hp : p ∈ l)
    (hz : z.toNat < m.size) (hc : t ≤ m.price (g p.right z)) :
    ((Array.ofFn (n := m.size) (fun j => switches m g t l j.val.toUInt64))[z.toNat]!).testBit
      p.place = true := by
  rw [read_at _ hz]
  simp only [Nat.toUInt64,UInt64.ofNat_toNat]
  exact bit_of_mem hp (decide_eq_true hc)

private theorem grouped_mem {a : Item α} {as : List (Item α)} (ha : a ∈ as) :
    ∃ u ∈ grouped m as, u.1 = tag m a ∧ a ∈ u.2 := by
  refine ⟨_, List.mem_map.mpr ⟨tag m a,
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),rfl⟩, rfl,?_⟩
  exact List.mem_filter.mpr ⟨ha,beq_self_eq_true _⟩

private theorem survives {a : Item α} (ha : a ∈ entries m l) (hb : back.toNat < m.size)
    (hc : t ≤ m.price (a.adjust back)) :
    ∃ row ∈ (Array.ofFn (n := m.size) fun i =>
        ((grouped m (entries m l)).map (restrictRow m t i.val.toUInt64)).filter
          (fun r => r.mask != 0))[back.toNat]!,
      row.tail = m.tail a.x ∧ row.head = m.head a.x ∧
      row.mask.testBit a.place = true ∧ a ∈ row.items := by
  rw [read_at _ hb]
  simp only [Nat.toUInt64, UInt64.ofNat_toNat]
  obtain ⟨u,hu,he,ha'⟩ := grouped_mem (m := m) ha
  have hm : a ∈ (restrictRow m t back u).items :=
    List.mem_filter.mpr ⟨ha',decide_eq_true hc⟩
  have hbit : (restrictRow m t back u).mask.testBit a.place = true := bit_of_mem hm rfl
  refine ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩,
    congrArg Prod.fst he,congrArg Prod.snd he,hbit,hm⟩
  change (!((restrictRow m t back u).mask == 0)) = true
  rw [nonzero hbit,Bool.not_false]

private theorem pass {a : Item α} {as : List (Item α)} {hit : Nat}
    (h : (hit == 0 || as.all fun i => !hit.testBit i.place || f i.x i.y) = true)
    (ha : a ∈ as) (hb : hit.testBit a.place = true) : f a.x a.y = true := by
  rw [nonzero hb,Bool.false_or] at h
  have hh := List.all_eq_true.mp h _ ha
  simpa only [hb,Bool.not_true,Bool.false_or] using hh

/-- Only boundary costs strictly below the threshold may suppress a pair. -/
theorem reached (h : launch (build m t ls) back pull push f = true)
    (hr : r ∈ ls) (hx : x ∈ r.2) (hb : back.toNat < m.size)
    (hp : (pull (m.tail x)).toNat < m.size) (hq : (push (m.head x)).toNat < m.size)
    (hk : m.head r.1 = 0 →
      t ≤ m.price (m.adjust x back) ∧ t ≤ m.price (m.shift r.1 (pull (m.tail x))) ∧
      t ≤ m.price (m.adjust r.1 (push (m.head x)))) :
    f x r.1 = true := by
  obtain ⟨k,hn⟩ := numbered hr 0
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have he : m.head r.1 = 0 := eq_of_beq (List.all_eq_true.mp h₁ _ hn)
  obtain ⟨hd,hc,hu⟩ := hk he
  let a := Item.mk x r.1 k (m.adjust x)
  have ha : a ∈ entries m (number 0 ls) :=
    List.mem_flatMap.mpr ⟨_,hn,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨row,hm,hv,hw,hi,hx'⟩ := survives ha hb (t := t) hd
  have hy := List.all_eq_true.mp h₂ _ hm
  refine pass hy hx' ?_
  rw [Nat.testBit_and,Nat.testBit_and,hv,hw,hi]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      at_switch (g := m.shift) hn hp hc⟩,at_switch (g := m.adjust) hn hq hu⟩

end Families

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
