module

public import ExactDiameters.Lifts.ModEightRow
meta import ModEightBall

/-! # The diameter upper bound in size six modulo eight

Choose a last column with minimum lift cost among matrices of the
given length. Its lift leaves a size-five matrix. If the sum of the
two length bounds exceeds 28, the finite test must discharge that
particular pair by another lift, by a neighbor, or by a known product. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ModEightBall

set_option autoImplicit false

private def choices (i : Fin 4096) (j : Fin 21) : List Lift :=
  difficult[i.val][j.val]

private theorem in_choices (i : Fin 4096) (d : ℕ) (hd : d < 21) (hlower : ¬d < 15)
    (p : Lift) (hc : p ∈ costly) (hp : possible i p = true)
    (high : 28 < d + p.first.length) (hodd : (shade p.build + d % 2) % 2 = 1) :
    p ∈ choices i ⟨d,hd⟩ := by
  simp only [choices, difficult, Vector.getElem_ofFn, ite_eq_right hlower,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨hc,hp⟩,high,hodd⟩

private theorem radius : ∀ i : Fin 32768, (get i.val).first.length ≤ 14 := by native_decide

private theorem checked_at {a : ByteArray} {ks : List ℕ} (k : ℕ) (r : E)
    (hc : lift a ks k = true) (hr : read k = r)
    (hd : dist a k < 21) (hlower : ¬dist a k < 15) (p : Lift)
    (hm : p ∈ choices (row r) ⟨dist a k,hd⟩) :
    let y := mul p.build (inv r)
    (test a y 28 p.first.length || solves a y 28 1 || exceptional ks y ||
      solves a y 28 3 || solves a y 28 5 || solves a y 28 7) = true := by
  subst r
  rw [lift, ite_eq_right hlower, dite_eq_left hd] at hc
  simp only [Fin.getElem_fin] at hc
  unfold choices at hm
  exact List.all_eq_true.mp hc _ hm

private theorem lift_sound {a : ByteArray} {ks : List ℕ}
    (prod : ShortProducts 5 8 28 ks)
    (ht : every (descends a) size = true) (hl : every (lift a ks) size = true)
    (y r : E) (hy : Least y) (hn : normal (col y) = col y) (hr : col r = 0)
    (p : Lift) (hpdef : p = get (col y))
    (he : mul p.build (inv r) = y) (level : len y = 29) : len y ≤ 28 := by
  let k := base r
  let d := dist a k
  have hk : k < size := base_lt r
  have hlabel := (Bool.and_eq_true_iff.mp (every_spec ht k hk)).1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, show read k = r from read_base hr] at hlabel
  have hd : d < 21 := Nat.lt_succ_of_le hlabel.1
  have hc := every_spec hl k hk
  by_cases high : 28 < d + p.first.length
  · have hp : p.first.length ≤ 14 := by
      rw [hpdef]
      exact radius ⟨col y, col_lt y⟩
    have hlower : ¬d < 15 := by omega
    have hodd : (shade p.build + d % 2) % 2 = 1 := by
      have hh := shade_mul p.build (inv r)
      rw [he, shade_len y, level, shade_len (inv r), len_inv, ← shade_len r, hlabel.2] at hh
      exact hh.symm
    have hm : p ∈ choices (row r) ⟨d,hd⟩ := by
      refine in_choices _ _ hd hlower _ ?_ (possible_of_least hr hy (by rw [hpdef]; rfl) he) high hodd
      simp only [costly, List.mem_map, List.mem_filter,
        List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨col y,⟨col_lt y,hn,?_⟩,hpdef.symm⟩
      rw [← hpdef]
      omega
    have h := checked_at k r hc (read_base hr) hd hlower p hm
    simp only [he, Bool.or_eq_true] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · rw [hpdef] at h
      exact test_sound ht hy h
    · exact solves_sound ht h
    · exact exceptional_sound prod h
    · exact solves_sound ht h
    · exact solves_sound ht h
    · exact solves_sound ht h
  · have hb : len p.build ≤ p.first.length := by rw [hpdef]; exact (plan_cost _).1
    have hr' : len r ≤ d := subgroup_bound ht r hr
    have hh : len y ≤ len p.build + len r := by
      rw [← he, ← len_inv r]
      exact model.len_mul _ _
    omega

theorem upper_of_check {ks : List ℕ} {depth : ℕ}
    (prod : ShortProducts 5 8 28 ks) (hc : certificate ks depth = true) :
    diameter 5 8 ≤ 28 := by
  simp only [certificate, Bool.and_eq_true] at hc
  obtain ⟨⟨hv,ht⟩,hl⟩ := hc
  apply diameter_le_of_missing_level (k := 28)
  intro g level
  obtain ⟨y,hy,hmin,hn⟩ := choose_least (every_spec hv) (pack g)
  obtain ⟨r,hr,he⟩ := model.split_off_column (get (col y)).build y (good_spec (every_spec hv _ (col_lt y))).1
  have hh : len y = 29 := by rw [hy, len, decode_pack]; exact level
  have he' : mul (get (col y)).build (inv (inv r)) = y := by rw [inv_twice]; exact he
  have hu := lift_sound prod ht hl y (inv r) hmin hn (inv_zero hr) _ rfl he' hh
  omega

end UnitriangularModularDiameter.Exact.ModEightBall
