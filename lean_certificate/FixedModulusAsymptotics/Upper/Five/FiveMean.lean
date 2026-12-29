module

public meta import FixedModulusAsymptotics.Upper.Five.Five
public import FixedModulusAsymptotics.Upper.Five.Five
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

namespace Sweep

open Binary Finset


namespace Five

open Track

variable {α : Type} [Fintype α] [DecidableEq α]

def weight (x : R) := 16*pen x + 10*nz x
def credit (w x y : Vec 5 α) : ℕ :=
  if mag (dot w x) = 1 ∧ dot w x • y = dot w y • x then 1 else 0
def reward (w x y : Vec 5 α) := 4*credit w x y + 5*matching (dot w) x y

theorem avg_sum : ∀ a : R, ∑ t : R, weight (a+t) = 168 := by native_decide
theorem unit_sum : ∀ a : R, ∑ t : R, (if mag (a+t) = 1 then 1 else 0 : ℕ) = 2 := by native_decide
theorem nz_sum : ∀ a : R, ∑ t : R, nz (a+t) = 4 := by native_decide
theorem same_sum : ∀ a b : R, ∑ t : R, same a (b+t) = 2*nz a := by native_decide

theorem edge {x y : Vec 5 α} (hx : x ≠ 0) :
    8*Fintype.card (Vec 5 α) ≤ 5 * ∑ w, reward w x y := by
  classical
  unfold reward
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  obtain ⟨u,hu⟩ := dual hx
  by_cases hp : y = dot u y • x
  · have eq (w : Vec 5 α) : dot w x • y = dot w y • x := by
      conv => lhs; rw [hp]
      conv => rhs; rw [hp]
      rw [dot_smul,smul_smul,mul_comm]
    have h := uniform hx (fun a => if mag a = 1 then 1 else 0) unit_sum
    simp only [credit,eq,and_true]
    omega
  have he : y - dot u y • x ≠ 0 := sub_ne_zero.mpr hp
  obtain ⟨w,hw⟩ := dual he
  let v := w + (-dot w x) • u
  have hv : dot v x = 0 := by unfold v; rw [dot_shift,hu]; ring
  have hv' : dot v y = 1 := by
    have e : dot w (y - dot u y • x) = dot w y - dot w (dot u y • x) := by
      simp [dot,mul_sub,sum_sub_distrib]
    rw [e,dot_smul] at hw
    unfold v; rw [dot_shift]
    rw [← hw]; ring
  have hl := line (fun t => matching (dot t) x y) v
  simp only [matching,dot_shift,hv,hv',mul_zero,add_zero,mul_one,same_sum,← mul_sum] at hl
  have := uniform hx nz nz_sum
  unfold matching
  omega


def pay (w : Vec 5 α) (xs : List (Vec 5 α)) := ((xs.map (dot w)).map weight).sum

theorem average (xs : List (Vec 5 α)) :
    ∑ w, pay w xs ≤ ∑ w, (32*xs.length + links (reward w) xs) := by
  induction xs with
  | nil => simp [pay,links]
  | cons x xs ih =>
    have he (w : Vec 5 α) : pay w (x::xs) = weight (dot w x) + pay w xs := rfl
    simp only [he,sum_add_distrib,links,List.length_cons,sum_const,card_univ,smul_eq_mul] at ih ⊢
    by_cases hx : x = 0
    · have h0 : weight 0 = 32 := by decide
      simp only [hx,dot_zero,h0,sum_const,card_univ,smul_eq_mul]
      linarith [Nat.zero_le (∑ w, reward w 0 (front xs))]
    linarith [uniform hx weight avg_sum,edge (y := front xs) hx]

omit [DecidableEq α] in
theorem offset (w : Vec 5 α) (xs : List (Vec 5 α)) :
    links (reward w) xs ≤ 4*links (hit (dot w)) xs + 5*reps (xs.map (dot w)) + 4*live (front xs) := by
  have seen (l : List (Vec 5 α)) :
      dot w (front l) = 0 ∨ dot w (front l) = first (l.map (dot w)) := by
    induction l with
    | nil => simp [front]
    | cons x xs ih =>
      rw [front,List.map_cons,first]
      by_cases h : x = 0
      · simpa [h,next] using ih
      rw [ite_eq_right h]
      by_cases he : dot w x = 0
      · exact .inl he
      simp [next,he]
  induction xs with
  | nil => simp [links]
  | cons x xs ih =>
    have h1 : matching (dot w) x (front xs) ≤ same (dot w x) (first (xs.map (dot w))) := by
      unfold matching
      rcases seen xs with h|h
      · rw [h,(same_zero _).1]; omega
      rw [h]
    have h2 : credit w x (front xs) + live (front xs) ≤ hit (dot w) x (front xs) + live (front (x::xs)) := by
      by_cases hx : x = 0
      · have h0 : mag (0:R) = 0 := by decide
        simp [hx,credit,hit,front,h0]
      rw [front,ite_eq_right hx]
      by_cases hy : front xs = 0
      · simp [hy,credit,hit,live,hx]; split <;> omega
      simp [credit,hit,live,hx,hy]
    rw [links,reward,links,List.map_cons,reps]
    omega

omit [DecidableEq α] in
theorem vanish (w : Vec 5 α) (xs : List (Vec 5 α)) (h : ∀ x ∈ xs, dot w x = 0) :
    pay w xs = 32*xs.length ∧ links (reward w) xs = 0 := by
  induction xs with
  | nil => simp [pay,links]
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := ih (fun a h' => h _ (List.mem_cons_of_mem _ h'))
    have h0 : weight 0 = 32 := by decide
    have hg : mag (0:R) = 0 := by decide
    change weight (dot w x) + pay w xs = _ ∧ _
    simp [h x (by simp),ha,hb,links,reward,credit,matching,hg,h0,(same_zero _).2]
    omega

theorem choose (xs : List (Vec 5 α)) (s : Finset α) (hs : s.Nonempty)
    (hz : ∀ w : Vec 5 α, (∀ a ∈ s, w a = 0) → ∀ x ∈ xs, dot w x = 0) :
    ∃ w, (∃ i ∈ s, w i ≠ 0) ∧ pay w xs ≤ 32*xs.length + links (reward w) xs := by
  by_contra! h
  apply (average xs).not_gt
  apply sum_lt_sum
  · intro w _
    by_cases he : ∃ i ∈ s, w i ≠ 0
    · exact (h w he).le
    push Not at he
    obtain ⟨ha,hb⟩ := vanish _ _ (hz w he)
    omega
  obtain ⟨i,hi⟩ := hs
  exact ⟨1,mem_univ _,h 1 ⟨i,hi,by simp⟩⟩

omit [DecidableEq α] in
theorem alternatives (w : Vec 5 α) (xs : List (Vec 5 α))
    (h : pay w xs ≤ 32*xs.length + links (reward w) xs) :
    (∀ z, ∃ n t, Pass (dot w) 1 z xs n t ∧ 36*n+9*t ≤ 67*xs.length+9*support xs+4) ∨
    9*price (xs.map (dot w)) ≤ 67*xs.length+4 := by
  by_cases hp : 9*price (xs.map (dot w)) ≤ 67*xs.length+4
  · exact Or.inr hp
  left
  intro z
  obtain ⟨t,ht,ht'⟩ := basic _ (dot_zero w) unit xs 1 (by decide) z
  refine ⟨_,_,ht,?_⟩
  have he (l : List (Vec 5 α)) : pay w l =
      16*(l.map (fun x => pen (dot w x))).sum + 10*((l.map (dot w)).map nz).sum := by
    induction l with
    | nil => simp [pay]
    | cons x l ih =>
      change weight (dot w x) + pay w l = _
      rw [ih,weight]
      simp only [List.map_cons,List.sum_cons]; ring
  rw [he] at h
  have : live (front xs) ≤ 1 := by unfold live; split <;> omega
  have := offset w xs
  rw [price,List.length_map] at hp
  have hh := reps_le (xs.map (dot w))
  rw [List.length_map] at hh
  omega

theorem scalar : ∀ a x y : R, a ≠ 0 →
    nz (a*x) = nz x ∧ next (a*x) (a*y) = a*next x y ∧
    same (a*x) (a*y) = same x y := by native_decide

theorem scale (a : R) (ha : a ≠ 0) (xs : List R) : price (xs.map (a*·)) = price xs := by
  have he : first (xs.map (a*·)) = a*first xs ∧ reps (xs.map (a*·)) = reps xs ∧
      (xs.map (a*·)).map nz = xs.map nz := by
    induction xs with
    | nil => simp [first,reps]
    | cons x l ih =>
      obtain ⟨hn,hf,hs⟩ := scalar a x (first l) ha
      simp only [List.map_cons,first,reps,ih.1,ih.2.1,ih.2.2,hn,hf,hs,and_self]
  simp [price,he.2.1,he.2.2]

end Five

end Sweep

end UnitriangularModularDiameter.FixedModulus
