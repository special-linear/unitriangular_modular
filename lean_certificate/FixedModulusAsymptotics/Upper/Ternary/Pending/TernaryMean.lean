module

public import FixedModulusAsymptotics.Upper.Ternary.Pending.PendingGraph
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

namespace Ternary

namespace Pending

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three

variable {ι : Type} [LinearOrder ι]


variable {Ω : Type} [Fintype Ω]

def avg (f : Ω → ℚ) := (∑ x, f x)/Fintype.card Ω

theorem avg_le {f g : Ω → ℚ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem avg_add (f g : Ω → ℚ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : Ω → ℚ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_mul (a : ℚ) (f : Ω → ℚ) :
    avg (fun x => a * f x) = a * avg f := by simp [avg,← mul_sum,mul_div_assoc]

theorem avg_const [Nonempty Ω] (a : ℚ) : avg (fun _ : Ω => a) = a := by
  simp [avg]

theorem avg_perm (f : Ω → ℚ) (e : Ω ≃ Ω) : avg (fun x => f (e x)) = avg f :=
  congrArg (· / (Fintype.card Ω:ℚ)) (Equiv.sum_comp e f)

open Graph

/-- Adding a dual vector for one representative cycles its three
values. Other data used by the current decision are unchanged. -/
theorem avg_cycle {Y : Type} (q : Ω → Y) (r : Ω → R) (F : Y → R → ℚ)
    (e : Ω ≃ Ω) (hq : ∀ x, q (e x) = q x) (hr : ∀ x, r (e x) = r x + 1) :
    avg (fun x => F (q x) (r x)) = avg (fun x => mean3 (F (q x))) := by
  let f (x : Ω) := F (q x) (r x)
  have he (x : Ω) : f x + f (e x) + f (e (e x)) = 3*mean3 (F (q x)) := by
    have hh : ∀ t : R, t = 0 ∨ t = 1 ∨ t = -1 := by decide
    simp only [f,hq,hr,mean3]
    rcases hh (r x) with h|h|h <;> rw [h] <;>
      simp only [zero_add,show (1:R)+1 = -1 by decide,neg_add_cancel] <;> ring
  have hh := congrArg avg (funext he)
  rw [avg_add,avg_add,avg_mul,avg_perm f e,show avg (fun x => f (e (e x))) = avg f from avg_perm f (e.trans e)] at hh
  change avg f = _
  linarith

namespace Graph

variable (g : Graph ι) (r : ι → Ω → R)

/-- An unprocessed singleton has a fresh sign under the current projection. -/
def Fresh (l : List ι) (q : Ω → Queue ι) :=
  ∀ j ∈ l, ∃ e : Ω ≃ Ω, (∀ x, q (e x) = q x) ∧ (∀ x, r j (e x) = r j x + 1) ∧
    ∀ k ∈ l, k ≠ j → ∀ x, r k (e x) = r k x

def advance (j : ι) (q : Ω → Queue ι) (x : Ω) := g.next j (q x) (r j x)

omit [Fintype Ω] in
theorem fresh_tail {l : List ι} {j : ι} {q : Ω → Queue ι}
    (h : Fresh r (j::l) q) (hl : j ∉ l) : Fresh r l (g.advance r j q) := by
  intro i hi
  obtain ⟨e,hq,he,hr⟩ := h _ (List.mem_cons_of_mem _ hi)
  have hji : j ≠ i := by rintro rfl; contradiction
  exact ⟨e,by simp [advance,hq,hr j (by simp) hji],he,
    fun k hk => hr k (List.mem_cons_of_mem _ hk)⟩

omit [Fintype Ω] in
theorem before_tail {l : List ι} {j : ι} {q : Ω → Queue ι}
    (h : ∀ x, before (q x) j) (hl : ∀ k ∈ l, j < k) :
    ∀ x, ∀ k ∈ l, before (g.advance r j q x) k := by
  intro x k hk
  unfold advance next
  split
  · exact fun p hp => (h x p hp).trans (hl k hk)
  cases q x with
  | none => exact fun p hp => by obtain rfl := Option.some.inj hp; exact hl k hk
  | some p =>
    split
    · exact fun u hu => by obtain rfl := Option.some.inj hu; exact hl k hk
    simp [before,hl k hk]


variable [Nonempty Ω]

theorem expected_step {l : List ι} {j : ι} {q : Ω → Queue ι} (h : Fresh r (j::l) q)
    (hj : ∀ x, before (q x) j) (hl : ∀ k ∈ l, j < k)
    (hp : avg (fun x => present (q x)) ≤ 2/3) :
    avg (fun x => g.adjusted (j::l) (q x)) ≤
      avg (fun x => g.points j (q x) (r j x)) + avg (fun x => g.adjusted l (g.advance r j q x)) ∧
    avg (fun x => present (g.advance r j q x)) ≤ 2/3 := by
  obtain ⟨e,hq,hr,_⟩ := h j (by simp)
  constructor
  · rw [← avg_add]
    refine le_trans ?_ (avg_cycle q (r j)
      (fun p y => g.points j p y + g.adjusted l (g.next j p y)) e hq hr).symm.le
    refine le_trans ?_ (avg_le fun x => g.local_bound l j (q x) (hj x) hl)
    rw [avg_add]
    refine le_add_of_nonneg_right ?_
    have he : 0 ≤ g.linked j l := by
      cases l with
      | nil => exact le_rfl
      | cons k l => simp [linked,ind]; split <;> norm_num
    simp only [show ∀ x : ℚ, g.linked j l * x / 20 = (g.linked j l / 20)*x by intro; ring]
    rw [avg_mul,avg_sub,avg_const]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hp)
  refine le_trans (avg_cycle q (r j) (fun p y => present (g.next j p y)) e hq hr).le ?_
  exact (avg_le (g := fun _ => 2/3) fun x => (g.step l j (q x) (hj x) hl).2).trans_eq
    (avg_const _)

def scan (r : ι → R) : List ι → Queue ι → ℚ × Queue ι
  | [],q => (0,q)
  | j::l,q =>
    let t := scan r l (g.next j q (r j))
    (g.points j q (r j) + t.1,t.2)

theorem expected {l : List ι} {q : Ω → Queue ι} (h : Fresh r l q)
    (hl : l.Pairwise (· < ·)) (hj : ∀ x, ∀ j ∈ l, before (q x) j)
    (hp : avg (fun x => present (q x)) ≤ 2/3) :
    let t := fun x => g.scan (fun j => r j x) l (q x)
    avg (fun x => g.adjusted l (q x)) ≤
      avg (fun x => (t x).1) + w*terminal*avg (fun x => present (t x).2) ∧
    avg (fun x => present (t x).2) ≤ 2/3 := by
  induction l generalizing q with
  | nil =>
    have he (x : Ω) : g.adjusted [] (q x) = w*terminal*present (q x) := by
      cases q x <;> simp [adjusted,debt,bonus,reward,flags,present,ind,E,value,loss,P,C]
    simp only [he,avg_mul,scan,avg_const,zero_add]
    exact ⟨le_rfl,hp⟩
  | cons j l ih =>
    obtain ⟨hjl,hl⟩ := List.pairwise_cons.mp hl
    have hh := fun x => hj x j (by simp)
    obtain ⟨ha,hb⟩ := g.expected_step r h hh hjl hp
    obtain ⟨hc,hd⟩ := ih (g.fresh_tail r h (fun he => (lt_irrefl j) (hjl j he))) hl
      (g.before_tail r hh hjl) hb
    simp only [scan,avg_add]
    exact ⟨ha.trans (by rw [add_assoc]; exact add_le_add le_rfl hc),hd⟩


theorem price_run {l : List ι} {q : Ω → Queue ι} (h : Fresh r l q)
    (hl : l.Pairwise (· < ·)) (hj : ∀ x, ∀ j ∈ l, before (q x) j)
    (hs : ∀ x, g.debt l (q x) = 0)
    (hp : avg (fun x => present (q x)) ≤ 1/3) :
    let t := fun x => g.scan (fun j => r j x) l (q x)
    avg (fun x => (1-beta)*(l.map (fun j => (nz (r j x):ℚ))).sum - (t x).1) +
        w*a*avg (fun x => present (q x)) ≤
      c*l.length + w*11/243 + w*terminal*avg (fun x => present (t x).2) ∧
    avg (fun x => present (t x).2) ≤ 2/3 := by
  obtain ⟨hb,he⟩ := g.expected r h hl hj (hp.trans (by norm_num))
  refine ⟨?_,he⟩
  have hh (j : ι) (hj : j ∈ l) : avg (fun x => (nz (r j x):ℚ)) = 2/3 := by
    obtain ⟨e,hq,hr,_⟩ := h _ hj
    have hu := avg_cycle q (r j) (fun _ z => (nz z:ℚ)) e hq hr
    rw [hu,avg_const]
    have h1 : (1:R) ≠ 0 := by decide
    have h2 : (-1:R) ≠ 0 := by decide
    norm_num [mean3,nz,h1,h2]
  have hu : avg (fun x => (l.map (fun j => (nz (r j x):ℚ))).sum) = l.length * 2/3 := by
    clear * - hh
    induction l with
    | nil => simp [avg_const]
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons,avg_add,hh j (by simp),List.length_cons,Nat.cast_succ]
      rw [ih (fun k hk => hh k (by simp [hk]))]
      ring
  have h0 : 0 ≤ avg (fun x => present (q x)) :=
    (avg_const (Ω := Ω) 0).symm.le.trans (avg_le fun x => by
      unfold present ind; split <;> norm_num)
  have hl' : avg (fun x => w*((1-present (q x))*E l.length+present (q x)*P l.length)) ≤
      avg (fun x => g.adjusted l (q x)) := by
    apply avg_le
    intro x
    rw [adjusted,hs,mul_zero,sub_zero]
    apply mul_le_mul_of_nonneg_left _ w_pos.le
    cases q x with
    | none => simp [present,ind,bonus,reward,flags]
    | some p => simpa [present,ind,bonus,reward,flags] using value_ge (l.map (g.mark p))
  have hav (u : Ω → ℚ) (z : ℚ) : avg (fun x => u x*z) = avg u*z := by
    simp only [mul_comm _ z,avg_mul]
  rw [avg_mul,avg_add,hav,hav,avg_sub,avg_const] at hl'
  rw [avg_sub,avg_mul,hu]
  have hm := mul_le_mul_of_nonneg_left (start_bound l.length _ h0 hp) w_pos.le
  change _ ≤ _ at hb
  norm_num [w,c,b,beta] at hb hm hl' ⊢
  linarith

end Graph

end Pending

end Ternary

end UnitriangularModularDiameter.FixedModulus
