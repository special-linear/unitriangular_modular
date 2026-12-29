module

public import FixedModulusAsymptotics.Upper.Radix.Planes
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false


namespace Radix

open Paths


namespace Lift

open Binary

variable {m : ℕ}
local notation "Z" => ZMod m

variable {b B : ℕ}


theorem partition (b : ℕ) (xs : List Z) :
    ∃ B, ∃ u v : Fin B → Z, ∃ x : Fin B → Fin b → Z, ∃ t,
      xs = pack u v x ++ t ∧ t.length < b+2 := by
  by_cases h : xs.length < b+2
  · exact ⟨0,0,0,0,xs,by simp [pack,flat],h⟩
  obtain ⟨u,v,l,rfl⟩ : ∃ u v l, xs = u::v::l := by
    cases xs with
    | nil => simp at h
    | cons u xs =>
      cases xs with
      | nil => simp at h
      | cons => exact ⟨_,_,_,rfl⟩
  have he : (l.take b).length = b := by simp at h; simp; omega
  obtain ⟨x,hx⟩ : ∃ x : Fin b → Z, List.ofFn x = l.take b := by
    rw [← List.ofFn_get (l.take b), List.ofFn_congr he]
    exact ⟨_,rfl⟩
  obtain ⟨B,U,V,X,t,ht,hl⟩ := partition b (l.drop b)
  refine ⟨B+1,Fin.cons u U,Fin.cons v V,Fin.cons x X,t,?_,hl⟩
  simp only [pack,flat,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.flatten_cons,
    List.append_assoc,List.cons_append,hx]
  unfold pack flat at ht
  rw [← ht,List.take_append_drop]
termination_by xs.length
decreasing_by simp_all; omega

theorem blank (m b B : ℕ) :
    row (m := m) (b := b) (B := B) 0 0 = List.replicate (B*(b+2)) 0 := by
  induction B with
  | zero => simp [row,flat]
  | succ B ih =>
    rw [Nat.succ_mul,add_comm (B*(b+2)),List.replicate_add,← ih]
    simp [row,flat,List.ofFn_succ,cell,List.replicate_succ]
    exact List.ofFn_const b _

theorem tailMask [NeZero m] (t : List Z) :
    Mask (1:Z) (List.replicate t.length 0) t (t.length*m) := by
  induction t with
  | nil => simp; exact .nil
  | cons a t ih =>
    have hh := Mask.cons 0 (a.val:ℤ) ih
    rw [List.length_cons,List.replicate_succ,Nat.succ_mul]
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val,mul_one,zero_add,Int.natAbs_natCast] at hh
    exact hh.weaken (by have := a.val_lt; omega)

namespace Book

variable (W : Book b)

def fees (m b B h g : ℕ) := (g + extra h b)*plane m b B + g*setup m b B h +
  b*plane m b B + g*scratch m b B (19^h)

theorem full [NeZero m] {h : ℕ} (g : ℕ) (hb : 0 < b) (hh : 0 < h) (hm : m ≤ 19^(h*g))
    {C : ℝ} (hc : ∑ x, ((W.word x).length:ℝ) ≤ 19^b*C)
    (u v : Fin B → Z) (x : Fin B → Fin b → Z) :
    ∃ n : ℕ, Steps (1::List.replicate (B*(b+2)) 0) (1::pack u v x) n ∧
      (n:ℝ) ≤ B*((h*g:ℕ)*C) + fees m b B h g := by
  let a : Fin B → Vec b := fun i j => (x i j).val
  obtain ⟨z,hz⟩ := W.select hc (h*g) a
  let y (i) := addShift (a i) z
  have hy (i j) : (y i j).natAbs ≤ 19^(h*g)*2 := by
    have hz' := (z j).val_lt
    have := (x i j).val_lt
    simp only [y,a,addShift]
    omega
  let t (i) := W.carry (h*g) (y i)
  have he := bits (g+extra h b) ((19:Z)^(h*g)) t (fun i j => W.small hb hh g _ (hy i) j)
  rw [blank] at he
  have hd := W.groups h g (1:Z) y
  rw [mul_one] at hd
  have hs : view (1:Z) y = fun i j => x i j + ((z j).val:Z) := by
    funext i j; simp [view,embed,y,a,addShift]
  rw [hs] at hd
  have hf := finish (19^h) (by positivity) x g 1 (fun i => (u i).val) (fun i => (v i).val)
    (fun i => by rw [← pow_mul]; exact (u i).val_lt.trans_le hm)
    (fun i => by rw [← pow_mul]; exact (v i).val_lt.trans_le hm)
  simp only [ZMod.natCast_zmod_val,mul_one] at hf
  have hr := ((he.trans hd).trans (common x (fun j => ((z j).val:Z))).rev).trans hf
  refine ⟨_,hr,?_⟩
  unfold fees
  change (↑(∑ i, W.price (h*g) (y i)) : ℝ) ≤ _ at hz
  simp only [Nat.cast_add]
  linarith

end Book


/-- Linear bound on the cost of writing a row after the fixed source. -/
def LineCost (m : ℕ) (r : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ xs : List (ZMod m), ∃ n : ℕ,
    Steps (1::List.replicate xs.length 0) (1::xs) n ∧ (n:ℝ) ≤ r*xs.length + K

theorem LineCost.mono {r s : ℝ} (h : LineCost m r) (hrs : r ≤ s) : LineCost m s := by
  obtain ⟨K,hK,hl⟩ := h
  refine ⟨K,hK,fun xs => ?_⟩
  obtain ⟨n,hs,hn⟩ := hl xs
  exact ⟨n,hs,hn.trans (by gcongr)⟩

open Book

/-- After taking b large enough, the lookup overhead and all local
taps together cost at most one row length per group. -/
theorem rowCost [NeZero m] (W : Book b) {r K : ℝ} {h : ℕ} (g : ℕ) (hr : 0 ≤ r)
    (hb : 0 < b) (hh : 0 < h) (hm : m ≤ 19^(h*g))
    (hB : h*K + (2*(h:ℝ)+4)*19^h ≤ b)
    (hc : ∑ x, ((W.word x).length:ℝ) ≤ 19^b*(r*b+K)) :
    LineCost m ((r*h+23)*g + 6*(extra h b + (b:ℝ)) + 4) := by
  let L : ℕ := (12*g + 3*(extra h b+b)+3)*m + 2*((b+2)*m)
  refine ⟨L,by positivity,fun xs => ?_⟩
  obtain ⟨B,u,v,x,t,rfl,ht⟩ := partition b xs
  obtain ⟨n,hs,hn⟩ := W.full g hb hh hm hc u v x
  let ys := pack u v x
  have he := ((Mask.same 1 ys).append (tailMask t)).translate
  rw [List.length_append, List.length_replicate,zero_add] at he
  rw [List.length_append,pack_len,List.replicate_add]
  have hw := (hs.after (List.replicate t.length 0)).trans he
  refine ⟨_,hw,?_⟩
  have hr' : 0 ≤ r*h*g + 23*g + 6*(extra h b+(b:ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hB (show 0 ≤ (g:ℝ)*B by positivity)
  have h2 := mul_nonneg (show 0 ≤ r*h*g + g by positivity) (show (0:ℝ) ≤ 2*B by positivity)
  have h3 := mul_nonneg hr' (Nat.cast_nonneg (α := ℝ) t.length)
  have h4 := mul_le_mul_of_nonneg_right (show (t.length:ℝ) ≤ b+2 by exact_mod_cast ht.le)
    (Nat.cast_nonneg (α := ℝ) m)
  simp only [ys,pack_len,L]
  unfold fees plane setup scratch at hn
  push_cast at hn ⊢
  linarith only [hn,h1,h2,h3,h4]



/-- For a given error tolerance, fix the group size h and then the block
width b before letting the number of digits grow. Pad the final partial
group to the next multiple of h. -/
theorem eventual_cost {r : ℝ} (hr : 0 ≤ r) (hd : DigitPrice r)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, LineCost m ((r+ε)*Nat.log 19 m) := by
  obtain ⟨K,_,hk⟩ := books hd
  obtain ⟨h,hh⟩ := exists_nat_gt (46/ε)
  have hh' : 0 < h := by exact_mod_cast (show (0:ℝ) < h from lt_trans (by positivity) hh)
  have hh'' := (div_lt_iff₀ he).mp hh
  obtain ⟨b,hb⟩ := exists_nat_gt (max (11:ℝ) (h*K+(2*(h:ℝ)+4)*19^h))
  have hb' : 11 ≤ b := by exact_mod_cast ((le_max_left _ _).trans hb.le)
  obtain ⟨W,hw⟩ := hk b hb'
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (2*(r*h+23+6*(extra h b+(b:ℝ))+4)/ε)
  filter_upwards [eventually_ge_atTop (19^k₀)] with m hm
  let k := Nat.log 19 m
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  let : NeZero m := ⟨hm'.ne'⟩
  have hmk : k₀ ≤ k := Nat.le_log_of_pow_le (by decide) hm
  have ht := (div_lt_iff₀ he).mp (hk₀.trans_le (Nat.cast_le.mpr hmk))
  have hpow : m ≤ 19^(h*(k/h+1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 19) m).le.trans ?_
    have he' : k+1 ≤ h*(k/h+1) := by
      have := Nat.mod_add_div k h
      rw [mul_add,mul_one]
      have := Nat.mod_lt k hh'
      omega
    exact Nat.pow_le_pow_right (by decide) he'
  apply (rowCost W (k/h+1) hr (by omega) hh' hpow ((le_max_right _ _).trans hb.le) hw).mono
  have hle : (h:ℝ)*(↑(k/h):ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k h
  have ha := mul_le_mul_of_nonneg_right hh''.le (Nat.cast_nonneg (α := ℝ) (k/h))
  have hc := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*r+ε by positivity)
  change _ ≤ (r+ε)*k
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [ha,hc,ht]


end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
