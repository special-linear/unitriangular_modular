module

public import FixedModulusAsymptotics.Lower.Counting.FlagCode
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

namespace Traces

open Pivots Finset


variable {d m p : ℕ}

local notation "G" => Unitriangular d m
local notation "N" => Nat.choose (d+1) 2
local notation "P" => ZMod p


theorem size_roots (d : ℕ) : Fintype.card (Root d) = (d+1).choose 2 := by
  unfold Root
  rw [Fintype.card_subtype,← Finset.univ_product_univ,Finset.card_product_filter_lt,
    card_univ,Fintype.card_fin]

theorem size_group (d : ℕ) (hm : 0 < m) : Nat.card (Unitriangular d m) = m^((d+1).choose 2) := by
  have h := heightSubgroup_card (d := d) (m := m) 1 hm
  rw [heightSubgroup_one, Nat.card_congr Subgroup.topEquiv.toEquiv] at h
  have e : Roots d 1 ≃ Root d :=
    Equiv.subtypeUnivEquiv fun r => by
      have := Fin.lt_def.mp r.property
      change 1 ≤ r.val.2.val - r.val.1.val
      omega
  rw [Nat.card_congr e,Nat.card_eq_fintype_card (α := Root d),size_roots] at h
  exact h

variable [NeZero m] [Fact p.Prime]

def high (h : p ∣ m) (g : G) (a : Root d) : Fin (m/p) :=
  ⟨(matrix g a.row a.col).val / p,
    (Nat.div_lt_iff_lt_mul (Fact.out : Nat.Prime p).pos).mpr
      (by rw [mul_comm,Nat.mul_div_cancel' h]; exact ZMod.val_lt _)⟩

theorem recover (h : p ∣ m) (f : ZMod m →+* P) {g g' : G}
    (hi : high h g = high h g')
    (he : (matrix g).map f = (matrix g').map f) : g = g' := by
  have hv (a : ZMod m) : a.val % p = (f a).val := by
    rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
  apply Subtype.ext; apply Units.ext
  ext i j
  change matrix g i j = matrix g' i j
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hh : (matrix g i j).val / p = (matrix g' i j).val / p :=
      congrArg Fin.val (congrFun hi (⟨(i,j),hij⟩:Root d))
    have hr : f (matrix g i j) = f (matrix g' i j) :=
      congrArg (fun A : SquareMatrix d p => A i j) he
    apply ZMod.val_injective
    have hc := Nat.mod_add_div (matrix g i j).val p
    have hc' := Nat.mod_add_div (matrix g' i j).val p
    rw [hv,hr,hh] at hc
    rw [hv] at hc'
    omega
  · rw [matrix_diagonal,matrix_diagonal]
  rw [matrix_of_lt _ hji,matrix_of_lt _ hji]

omit [Fact p.Prime] [NeZero m] in
theorem large {α β : Type} [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β] (p : α → β) :
    ∃ b, Fintype.card α ≤ Fintype.card β * (univ.filter fun a => p a = b).card := by
  obtain ⟨b,_,h⟩ := exists_max_image (univ : Finset β)
    (fun b => (univ.filter fun a => p a = b).card) univ_nonempty
  have he := sum_fiberwise (univ : Finset α) p (fun _ => 1)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at he
  refine ⟨b,?_⟩
  rw [← he]
  exact (sum_le_sum h).trans_eq (by simp)

theorem fiber (h : p ∣ m) (f : ZMod m →+* P) (s : Finset G)
    (π : State (d+1)) (hπ : Function.Injective π)
    (hs : ∀ g ∈ s, ∃ B, Pivots.Flag ((matrix g).map f) B π) :
    s.card ≤ (m/p)^N*p^(d+1+invs π) := by
  choose B hb using fun g : s => normalize (hs _ g.property).choose_spec
  let e (g : s) := (high h g.val,code ((matrix g.val).map f) (B g) π)
  have he : Function.Injective e := by
    have hu (g : G) : Upper ((matrix g).map f) := by
      constructor
      · intro i; simp [matrix_diagonal]
      intro i j hj; simp [matrix_of_lt g hj]
    intro a b hh
    exact Subtype.ext (recover h f (congrArg Prod.fst hh)
      (decode hπ (hu _) (hu _) (hb a) (hb b) (congrArg Prod.snd hh)))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,size_roots,cell_count] using Fintype.card_le_of_injective e he


/-- Keep the largest single pivot fiber. Its missing inversion count
costs a factor at most p^n n^n before raising the ratio z/y. -/
theorem many (h : p ∣ m) (w : G → Word d) (hw : ∀ g, (w g).eval m = g) :
    ∃ (s : Finset G) (k : ℕ), m^N ≤ (d+1)^(d+1)*s.card ∧
      p^N ≤ ((d+1)^(d+1)*p^(d+1))*p^k ∧
      ∀ g ∈ s, k ≤ invs (play ((w g).map Prod.fst)) := by
  classical
  have hm := NeZero.pos m
  have hc := size_group d hm
  let : Finite G := (Nat.card_pos_iff.mp (hc.symm ▸ (by positivity : 0 < m^N))).2
  let := Fintype.ofFinite G
  let f := ZMod.castHom h P
  choose B π hπ using fun g => flag_word f (w g)
  obtain ⟨a,ha⟩ := large π
  let s := univ.filter (fun g => π g = a)
  have he : m^N ≤ (d+1)^(d+1)*s.card := by
    rw [← hc,Nat.card_eq_fintype_card]
    simpa [State,s] using ha
  have hh (g) (hg : g ∈ s) :
      Pivots.Flag ((matrix g).map f) (B g) a ∧ Dominates a (play ((w g).map Prod.fst)) := by
    have := hπ g
    rwa [hw g,(mem_filter.mp hg).2] at this
  have hs : s.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity : 0 < m^N) he))
  obtain ⟨g,hg⟩ := hs
  have hi := (hh g hg).1.inj
  have hb := fiber h f s a hi (fun g hg => ⟨_,(hh _ hg).1⟩)
  refine ⟨s,invs a,he,?_,fun g hg => (hh g hg).2.inversions hi (play_injective _)⟩
  have hd : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm h) (Fact.out : Nat.Prime p).pos
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hd N)
  calc
    _ = m^N := by rw [← mul_pow,mul_comm (m/p),Nat.mul_div_cancel' h]
    _ ≤ _ := he
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [pow_add]; ring

/-- The pivot count incurs a uniform polynomial factor per position.
The ratio z/y for all seven rows lies between 1 and 2^8. -/
theorem selected (h : p ∣ m) (hd : m ≤ d+1) (w : G → Word d)
    (hw : ∀ g, (w g).eval m = g) (L : ℕ) (hl : ∀ g, (w g).length ≤ L)
    {r t : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2^8) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ s : Finset G,
      ((m:ℝ)*r)^N * t^L ≤ ((↑(d+1:ℕ):ℝ)^(17*(d+1))) *
        ∑ g ∈ s, r^invs (play ((w g).map Prod.fst)) * t^(w g).length := by
  obtain ⟨s,k,hs,hk,hw'⟩ := many h w hw
  refine ⟨s,?_⟩
  have hp := (Fact.out : Nat.Prime p).two_le
  have hp' : p ≤ d+1 := (Nat.le_of_dvd (NeZero.pos m) h).trans hd
  let n := d+1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  have hsc : (m:ℝ)^N ≤ (n:ℝ)^n*s.card := by exact_mod_cast hs
  have hkc : r^N ≤ (n:ℝ)^(16*n)*r^k := by
    rcases le_total N k with he|he
    · exact (pow_le_pow_right₀ hr he).trans (le_mul_of_one_le_left
        (by positivity) (one_le_pow₀ hn))
    have ha : p^(N-k) ≤ n^n*n^n := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < p^k by positivity)
      rw [← pow_add,Nat.sub_add_cancel he]
      exact hk.trans (by unfold n; gcongr)
    have hc : (p:ℝ)^(N-k) ≤ (n:ℝ)^n*n^n := by exact_mod_cast ha
    calc
      _ = r^(N-k)*r^k := by rw [← pow_add,Nat.sub_add_cancel he]
      _ ≤ ((p:ℝ)^8)^(N-k)*r^k := by gcongr; exact hr'.trans (by gcongr; exact_mod_cast hp)
      _ = ((p:ℝ)^(N-k))^8*r^k := by rw [← pow_mul,mul_comm 8,pow_mul]
      _ ≤ ((n:ℝ)^n*n^n)^8*r^k := by gcongr
      _ = _ := by rw [← pow_add,← pow_mul,show (n+n)*8 = 16*n by omega]
  have hsum : (s.card:ℝ)*(r^k*t^L) ≤
      ∑ g ∈ s, r^invs (play ((w g).map Prod.fst)) * t^(w g).length := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply sum_le_sum
    intro g hg
    exact mul_le_mul (pow_le_pow_right₀ hr (hw' _ hg))
      (pow_le_pow_of_le_one ht.le ht' (hl _)) (by positivity) (by positivity)
  rw [mul_pow]
  calc
    _ ≤ ((n:ℝ)^n*s.card)*((n:ℝ)^(16*n)*r^k)*t^L := by gcongr
    _ = (n:ℝ)^(17*n)*(s.card*(r^k*t^L)) := by rw [show 17*n = n+16*n by omega,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)


end Traces

end UnitriangularModularDiameter.FixedModulus
