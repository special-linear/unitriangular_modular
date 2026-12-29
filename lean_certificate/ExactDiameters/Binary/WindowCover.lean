module

public import ExactDiameters.Binary.WindowOrbit

/-! # Completeness of the binary search at length 54 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

open BinaryBall (size distance)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {a : ByteArray} {v i d t s b : ℕ} {x y : W}

private theorem lookup {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (hi : i < n) :
    (Vector.ofFn f).toArray[i]! = f ⟨i,hi⟩ := by
  simp [getElem!_pos, hi]

private theorem member {n : ℕ} (f : ℕ → Guide) (hi : i < n) :
    f i ∈ (Vector.ofFn (n := n) fun j => f j.val).toList := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i,by simpa using hi,?_⟩
  simp

private theorem mem9 (hv : v < 256) (hd : d ≤ 34) (hb : 37 ≤ d + (guide 8 v).cost) :
    guide 8 v ∈ columns9.toArray[d]! := by
  rw [columns9, lookup _ (show d < 35 by omega), List.mem_filter]
  exact ⟨member (guide 8) hv, decide_eq_true hb⟩

private theorem mem10 (hv : v < 512) : guide 9 v ∈ columns10.toArray[(guide 9 v).cost]! := by
  have ht : (guide 9 v).cost < 18 := Nat.lt_succ_of_le (costs10 ⟨v,hv⟩)
  rw [columns10, lookup _ ht, List.mem_filter]
  exact ⟨member (guide 9) hv, beq_self_eq_true _⟩

private theorem mem_level (hb : b < 50) (hl : 11 ≤ t) (hu : t ≤ 17) (hs : 54 ≤ b+t) :
    t ∈ levels.toArray[b]! := by
  rw [levels, lookup _ hb, List.mem_filter]
  refine ⟨?_,decide_eq_true hs⟩
  simp only [List.mem_cons, List.not_mem_nil]
  omega

private theorem inspect_sound (ha : labels a = true) (hv : v < 512)
    (ht : Least10 (guide 9 v).cost) (hy : Bad (lift (guide 9 v) y))
    (he : small y = small x)
    (h : columns10.toArray[(guide 9 v).cost]!.all (inspect a x (guide 9 v).cost) = true) :
    False := by
  have hx : Bad (lift (guide 9 v) x) := by
    refine bad_congr ?_ hy
    rw [guide10_up hv, guide10_up hv]
    exact travel_congr _ _ _ (embed_congr _ _ he)
  have hc := List.all_eq_true.mp h _ (mem10 hv)
  simp only [inspect, hx.2.1, min10_of_bad hx ht, Bool.not_true, Bool.false_or] at hc
  exact hx.2.2 (finish_sound ha hc hx.1)

private theorem extend_sound (ha : labels a = true) (hv : v < 512)
    (ht : Least10 (guide 9 v).cost) (hx : Needed v x)
    (h : extend a x (guide 9 v).cost = true) : False := by
  obtain ⟨y,ho,hy⟩ := hx
  simp only [extend, Bool.and_eq_true] at h
  rcases ho with he|he|he|he
  · exact inspect_sound ha hv ht hy he h.1.1
  · exact inspect_sound ha hv ht hy (he.trans (small_inverse x).symm) h.2.1
  · exact inspect_sound ha hv ht hy (matrix_injective (he.trans (small_flip x).symm)) h.1.2
  · rw [← small_inverse] at he
    exact inspect_sound ha hv ht hy (matrix_injective (he.trans (small_flip _).symm)) h.2.2

private theorem level_sound (ha : labels a = true) (hv : v < 512)
    (ht : Least10 (guide 9 v).cost) (hx : Needed v x)
    (h : level a x (guide 9 v).cost = true) : False := by
  have hl := needed_bound hv hx
  have hu : (guide 9 v).cost ≤ 17 := costs10 ⟨v,hv⟩
  simp only [level, needed_parity hv hx, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · have := solves9_sound ha h
    omega
  exact extend_sound ha hv ht hx h

private theorem recover9 (x : W) :
    small ((guide 8 (col9 x)).up.act
      (spread ((gather (run x (plan9 x).down)).toNat.toUInt64))) = small x := by
  have he := restored _ (clear9 checked_plans x)
  rw [guide9_up (col9_lt x), Nat.toUInt64, UInt64.ofNat_toNat]
  have hw : (prepare 8 (col9 x)).up = (plan9 x).down.reverse := by rw [plan9_eq]; rfl
  rw [hw, run_congr _ _ _ he, run_back]

private theorem check_sound {jobs : ℕ} (ha : labels a = true) (h : check a jobs = true)
    (hv : v < 512) (hx : Needed v x) (ht : Least10 (guide 9 v).cost)
    (hs : Least9 v (at9 x).cost) : False := by
  let k := (gather (run x (plan9 x).down)).toNat
  let d := distance a k
  let p := guide 8 (col9 x)
  let r := p.up.act (spread k.toUInt64)
  have hr : Needed v r := needed_congr (recover9 x).symm hx
  rw [at9_eq] at hs
  have hm : min9 r p.cost = true := min9_of_needed hr hs
  have hk : k < size := gather_lt _
  have hd : d ≤ 34 := label_cap ha hk
  have hp : p.cost ≤ 15 := costs9 ⟨_,col9_lt x⟩
  have hu : (guide 9 v).cost ≤ 17 := costs10 ⟨v,hv⟩
  have hl := needed_bound hv hx
  have hl' : 11 ≤ (guide 9 v).cost := by have := limit9 x; omega
  have hb : size9 x ≤ d + p.cost := by
    have := (short_run x (plan9 x).down).trans
      (Nat.add_le_add_right (clear_bound ha (clear9 checked_plans x)) _)
    change size9 x ≤ d + (plan9 x).down.length at this
    rw [plan9_eq] at this
    exact this
  have hm9 : 37 ≤ d + p.cost := by omega
  have hc := Slices.spec h k (Nat.zero_le _) (by simpa using hk)
  have hf := List.all_eq_true.mp hc _ (mem9 (col9_lt x) hd hm9)
  change (!min9 r p.cost || levels.toArray[d + p.cost]!.all (level a r)) = true at hf
  rw [hm, Bool.not_true, Bool.false_or] at hf
  apply level_sound ha hv ht hr
  exact List.all_eq_true.mp hf _ (mem_level (by omega) hl' hu (by omega))

theorem covers {jobs : ℕ} (ha : labels a = true) (h : check a jobs = true) :
    Covers 9 2 54 [6683514372184] := by
  intro g hg
  obtain ⟨b,rfl⟩ := key_exists g
  refine ⟨6683514372184, by simp, ?_⟩
  by_contra hn
  have he : shade b = false := by
    apply val_inj
    rw [shade_len]
    exact (hg.2 (dvd_refl 2)).trans (by decide)
  obtain ⟨v,hv,x,hx,ht,hs⟩ := choose ⟨b,hg.1,he,hn⟩
  exact check_sound ha h hv hx ht hs

end UnitriangularModularDiameter.Exact.DoubleSweep
