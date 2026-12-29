module

public import ExactDiameters.Insertion.GapJobs

/-! # Completeness of the double-insertion computation -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

open Insertion Bits

variable {m i j z pass : ℕ} {P : Prop} {xs : List Source}

def Still (m i j z : ℕ) : Option Jobs → Prop
  | none => True
  | some a => Pending m i j z a

theorem advance_still (hm : m ≤ 20) (hz : z < m)
    (hi : i < size m) (hj : j < size m)
    (ht : ∀ s ∈ xs, Justified m i j z P (table m pass s))
    (hp : ¬P) (todo : Option Jobs) (h : Still m i j z todo) :
    Still m i j z (advance m pass todo xs) := by
  have hh : ∀ t ∈ xs.map (table m pass), Justified m i j z P t := by
    intro t h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact ht s hs
  unfold advance
  split
  · exact h
  · cases todo with
    | none => exact start_puts hm hz hh hp hi hj #[]
    | some a => exact resume_puts hm hz hh hp hj h

theorem group_member (xs : List Source) (g : List Source) (hg : g ∈ groups xs)
    (x : Source) (hx : x ∈ g) : x ∈ xs := by
  unfold groups at hg
  split at hg
  · contradiction
  · rename_i a b c d e ys
    rcases List.mem_cons.mp hg with rfl|hy
    · exact (show x ∈ [a,b,c,d,e] ++ ys from List.mem_append.mpr (Or.inl hx))
    · exact (show x ∈ [a,b,c,d,e] ++ ys from
        List.mem_append.mpr (Or.inr (group_member ys _ hy x hx)))
  · simp only [List.mem_singleton] at hg
    rwa [← hg]
termination_by xs.length

theorem run_sound (hm : m ≤ 20) (hz : z < m) (hi : i < size m) (hj : j < size m)
    (ht : ∀ pass, ∀ s ∈ xs, Justified m i j z P (table m pass s))
    (h : run m xs = true) : P := by
  by_contra hp
  have next (pass : ℕ) {todo : Option Jobs} (ha : Still m i j z todo)
      {gs : List (List Source)} (hg : ∀ g ∈ gs, g ∈ groups xs) :
      Still m i j z (gs.foldl (advance m pass) todo) := by
    refine fold_good ha ?_
    intro b hb g hg'
    exact advance_still hm hz hi hj (fun s hs =>
      ht _ s (group_member xs g (hg _ hg') s hs)) hp b hb
  have ha := next 2 (todo := none) (gs := (groups xs).take 1) (by trivial)
    (fun _ hg => List.mem_of_mem_take hg)
  have hb := next 1 (gs := groups xs) ha (fun _ hg => hg)
  have hc := next 0 (gs := groups xs) hb (fun _ hg => hg)
  have finish (a : Option Jobs) (hs : Still m i j z a) (he : a.any (fun v => v.isEmpty) = true) :
      False := by
    cases a with
    | none => contradiction
    | some a => exact pending_ne hs he
  exact finish _ hc h

variable [NeZero m] {words : List (Word 2)} {x : Middle m}

theorem checked_middle {split : ℕ} (hm : m ≤ 20) (hm' : 2 ≤ m)
    (h : ShortMiddle m words) (hp : RunPairings m words)
    (hc : verify m split words = true) (hx : ordered x)
    (u v : Side m) (hu : code false u < size m) (hv : code true v < size m)
    (z : ZMod m) : Attains words x u v z := by
  rw [verify, Bool.and_eq_true] at hc
  let xs := inputs m words
  let k := middleKey x
  have hk : k ∈ keys xs := by
    obtain ⟨w,hw,_,he⟩ := h x hx
    apply List.mem_toArray.mpr
    apply List.mem_eraseDups.mpr
    refine List.mem_map.mpr ⟨(k, source m w),?_,rfl⟩
    exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,List.all_eq_true.mp hc.1 w hw⟩,
      by simp only [he,k]⟩
  obtain ⟨l,hl,he⟩ := Array.mem_iff_getElem.mp hk
  have hr : run m (withKey xs k) = true := by
    have hc' := Slices.spec (p := fun i => run m (withKey xs (keys xs)[i]!))
      (s := 0) (n := (keys xs).size) (d := split) hc.2 l (Nat.zero_le _) (by simpa using hl)
    rwa [getElem!_pos (keys xs) l hl, he] at hc'
  refine run_sound hm (ZMod.val_lt z) hu hv ?_ hr
  intro pass s hs
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hs
  obtain ⟨hp',he'⟩ := List.mem_filter.mp hp'
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp'
  obtain ⟨hw,hg⟩ := List.mem_filter.mp hw
  have hw' : entries m w = x := middle_inj (eq_of_beq he')
  rw [← hw']
  exact table_sound hm hm' hu hv hp hw hg z pass

theorem remaining_of_check {split : ℕ} (hm : m ≤ 20) (hm' : 2 ≤ m)
    (h : ShortMiddle m words) (hp : RunPairings m words)
    (hc : verify m split words = true) : Remaining m words := by
  intro x hx u v _ _ z _
  have both := checked_middle hm hm' h hp hc hx
  have left (u v : Side m) (z : ZMod m) (hu : code false u < size m) :
      Attains words x u v z := by
    rcases one_sign true v with hv|hv
    · exact both u v hu hv z
    · simpa using (both u (-v) hu hv (-z)).neg_column
  rcases one_sign false u with hu|hu
  · exact left u v z hu
  · simpa using (left (-u) v (-z) hu).neg_row

end UnitriangularModularDiameter.Exact.GapSearch
