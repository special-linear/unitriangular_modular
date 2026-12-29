module

public import ExactDiameters.Lifts.QuarticSolve

/-! # The diameter upper bound in size seven modulo four

Choose a last column with minimum lift cost among matrices of the
given length. Its lift leaves a size-six matrix. If the sum of the
two length bounds exceeds 30, the finite test must discharge that
particular pair by another lift or a neighbor. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.QuarticBall

set_option autoImplicit false

private theorem lift_sound {a : ByteArray}
    (ht : every (descends a) size = true) (hl : every (lift a) size = true)
    (y r : E) (hy : Least y) (hn : normal (col y) = col y) (hr : col r = 0)
    (he : mul (get (col y)).build r = y) : len y ≤ 30 := by
  let k := base r
  let d := dist a k
  let p := get (col y)
  have hk : k < size := base_lt r
  have hd : d < 23 := Nat.lt_succ_of_le
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (every_spec ht k hk)).1)
  have hc := every_spec hl k hk
  by_cases high : 30 < d + p.first.length
  · rw [lift, dite_eq_left hd] at hc
    have hm : p ∈ difficult[d] := by
      simp only [difficult, Vector.getElem_ofFn, List.mem_map, List.mem_filter,
        List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨col y,⟨col_lt y,hn,high⟩,rfl⟩
    have h := List.all_eq_true.mp hc _ hm
    have hread : read k = r := read_base hr
    change mul p.build r = y at he
    simp only [hread, he, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact test_sound ht hy h
    · exact solves_sound ht h
    · exact solves_sound ht h
    · exact solves_sound ht h
  · have hb : len p.build ≤ p.first.length := (plan_cost _).1
    have hr' : len r ≤ d := subgroup_bound ht r hr
    have hh : len y ≤ len p.build + len r := by
      change mul p.build r = y at he
      rw [← he, len, decode_mul]
      exact length_mul _ _
    omega

theorem upper_of_check {depth : ℕ}
    (hc : certificate depth = true) :
    diameter 6 4 ≤ 30 := by
  simp only [certificate, Bool.and_eq_true] at hc
  obtain ⟨⟨hv,ht⟩,hl⟩ := hc
  apply diameter_le_iff.mpr
  intro g
  obtain ⟨y,hy,hmin,hn⟩ := choose_least (every_spec hv) (pack g)
  obtain ⟨r,hr,he⟩ := model.split_off_column (get (col y)).build y (good_spec (every_spec hv _ (col_lt y))).1
  have hu := lift_sound ht hl y r hmin hn hr he
  rw [hy, len, decode_pack] at hu
  exact hu


end UnitriangularModularDiameter.Exact.QuarticBall
