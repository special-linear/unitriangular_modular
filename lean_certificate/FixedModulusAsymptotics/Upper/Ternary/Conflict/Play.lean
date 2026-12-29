module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Tiles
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

namespace Conflict

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Pending.Graph

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]


variable {F : Ω → Read} {Z B : Columns} {i j n d : ℕ} {l s : List Col}
    {r a : List ℕ} {k : Bool} {q : Ω → Q} {p : Ω → ℚ}


theorem finish_price (B : Columns) (q : Q) (j : ℕ) (t : ℚ) :
    endCost B j q t ≤ t + fund B [] q + 1 := by
  rw [end_near,end_fund]
  have hi (b : Bool) : ind b ≤ 1 := by cases b <;> norm_num [ind]
  unfold present
  norm_num [w,beta,terminal]
  linarith [hi q.isSome,hi (near j q)]

/-- Induction over a whole block. The price includes the credit for
output doubles. Each old double is charged separately. -/
theorem Tiles.play (h : Tiles Z j l r d a k) (hj : i+s.length = j)
    (hs : ∀ x, Prefix (F x) B i s n (p x) (q x))
    (hc : k = true → ∀ x, Sealed (F x) B i s n (p x) (q x))
    (hr : Fresh (draw F Z) r q)
    (hp : avg (fun x => present (q x)) ≤ 2/3) (he : l = [] → ∀ x, Closed (F x) B i s n (p x+2)) :
    ∃ price : Ω → ℚ, (∀ x, Closed (F x) B i (s++l) (n+r.length) (price x)) ∧
      avg price + beta*d ≤ avg p + c*r.length + e*d + avg (fun x => fund B a (q x)) + 3 := by
  induction h generalizing s n p q with
  | nil j =>
    refine ⟨fun x => p x + fund B [] (q x) + 3,?_,?_⟩
    · intro x r hr
      have hb := finish_price B (q x) j (p x)
      rw [end_near] at hb
      simp only [List.append_nil,List.length_nil,add_zero]
      refine (he rfl x r hr).mono ?_
      unfold ind at hb; split at hb <;> norm_num [beta] at hb <;> linarith
    · simp [avg_add,avg_const]
  | @zero j l r d a k h ih =>
    have hv (x : Ω) : Sealed (F x) B i (s++[0]) n (p x) (q x) :=
      ⟨(hs x).blank,(hs x).gap,((hs x).valid.after
        (show i+s.length < i+(s++[(0:Col)]).length by simp)).2⟩
    obtain ⟨w,hw,hh⟩ := ih (s := s++[0]) (by simp [← hj,add_assoc])
      (fun x => (hv x).1) (fun _ => hv) hr hp (fun _ x r hr => ((hv x).2.1 _ hr).mono (by linarith))
    exact ⟨w,by simpa using hw,hh⟩
  | @one j l r d a h ih =>
    have hv (x : Ω) : before (q x) j := by
      intro p hq; rw [← hj]; exact ((hs x).valid p hq).1
    have hu : ∀ u ∈ r, j < u := fun u hu => (h.range.1 u hu).1
    have hf := FreshPart (t := j::a) hr (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · simp
      simp [h.range.2 _ hb])
    obtain ⟨hw,hp'⟩ := single_mean B q (draw F Z) hf hv
      (fun b hb => hu _ (h.range.2 _ hb)) hp
    let p' := fun x => p x+singlePrice B j (q x) (draw F Z j x)
    let q' := fun x => (graph B).next j (q x) (draw F Z j x)
    have h' (x : Ω) : Prefix (F x) B i (s++[Z j]) (n+1) (p' x) (q' x) := by
      simpa only [hj,p',q',draw] using (hs x).single (Z j)
    have hr' := (graph B).fresh_tail (draw F Z) hr (fun h => (lt_irrefl j) (hu j h))
    obtain ⟨t,ht,ht'⟩ := ih (s := s++[Z j]) (p := p') (q := q') (n := n+1)
      (by simp [← hj,add_assoc]) h' (by simp) hr' hp' (by
        intro _ x r hr
        obtain ⟨v,hv,hx⟩ := clean (r.Y (i+s.length))
        by_cases hz : F x (Z j) = 0
        · have hh := (hs x).hide hz r hr
          refine hh.mono ?_
          unfold p' singlePrice draw
          simp [hj,hz,nz,points,back,score,endCost]
        have hh := preferred (hs x).plan.1 hz hr
        refine hh.mono ?_
        have h1 := paid_le (r.Y (i+s.length) + prefer (F x r.H) (F x (Z j)))
        have h2 : (graph B).score j (q x) (F x (Z j)) ≤ 1 := by
          unfold score; split <;> try norm_num
          cases q x <;> simp
          split <;> norm_num
        have h3 : ind (near (i+s.length) (q x)) ≤ 1 := by unfold ind; split <;> norm_num
        unfold p' singlePrice draw
        rw [end_near]
        simp only [points,back,hz,ite_false,nz,Nat.cast_one,w,beta]
        have h4 : (paid (r.Y (i+s.length) + prefer (F x r.H) (F x (Z j))) : ℚ) ≤ 1 :=
          by exact_mod_cast h1
        linarith)
    refine ⟨t,by simpa [add_assoc,add_comm,add_left_comm] using ht,?_⟩
    simp only [p',q',avg_add] at ht'
    rw [List.length_cons,Nat.cast_succ]; linarith

  | @pair j l r d a k u hu h ih =>
    let q' := fun x => afterPair (q x) (draw F Z j x)
    let p' := fun x => p x + (nz (draw F Z j x):ℚ) - beta
    have hh (x : Ω) : Sealed (F x) B i (s++[Z j,u]) (n+1) (p' x) (q' x) := by
      have hh := hc rfl x
      have ht := hh.1.sealPair (by rw [end_far hh.2.2]; exact hh.2.1) hu
      rw [end_far hh.2.2] at ht
      exact ht
    obtain ⟨hx,hr'⟩ := fresh_pair hr (by
      intro b hb
      have := (h.range.1 b hb).1; omega)
    obtain ⟨ha,hp'⟩ := drop_mean B q _ hx hp
    have hj' : i+(s++[Z j,u]).length = j+2 := by simp [← hj,add_assoc]
    have hi := h.begin_run (B := B) (q := q') (by
      intro x; rw [← hj']; exact ⟨(hh x).2.2,(hh x).1.valid⟩) hp'
    obtain ⟨t,ht,ht'⟩ := ih hj' (fun x => (hh x).1) (fun _ => hh) hr' (hp'.trans (by norm_num))
      (fun _ x r hr => ((hh x).2.1 _ hr).mono (by linarith))
    refine ⟨t,by simpa [add_assoc,add_comm,add_left_comm] using ht,?_⟩
    simp only [p',q',avg_sub,avg_const,avg_add] at ht'
    unfold q' at hi
    simp only [List.length_cons,Nat.cast_succ]; linarith
  | @triple j l r d a k u hu h ih =>
    let q' := fun x => send j (q x) (draw F Z j x) (draw F Z (j+1) x)
    let p' := fun x => p x + charge B j (q x) (draw F Z j x) (draw F Z (j+1) x) - beta
    have hh (x : Ω) : Sealed (F x) B i (s++[Z j,Z (j+1),u]) (n+2) (p' x) (q' x) := by
      simpa only [p',q',draw,hj] using terminal_pair (hs x) (Z j) hu
    obtain ⟨hx,hy,hr'⟩ := fresh_triple hr (by
      intro b hb
      have := (h.range.1 b hb).1; omega)
    obtain ⟨ha,hp'⟩ := terminal_mean B j q _ _ hx hy
    have hj' : i+(s++[Z j,Z (j+1),u]).length = j+3 := by simp [← hj,add_assoc]
    have hi := h.begin_run (B := B) (q := q') (by
      intro x; rw [← hj']; exact ⟨(hh x).2.2,(hh x).1.valid⟩) hp'
    obtain ⟨t,ht,ht'⟩ := ih hj' (fun x => (hh x).1) (fun _ => hh) hr' (hp'.trans (by norm_num))
      (fun _ x r hr => ((hh x).2.1 _ hr).mono (by linarith))
    refine ⟨t,by simpa [add_assoc,add_comm,add_left_comm,show 2 = 1+1 by rfl] using ht,?_⟩
    simp only [p',q',avg_sub,avg_const,avg_add] at ht'
    unfold q' at hi
    have hf (p : Q) : fund B [] p = - (w*terminal)*present p - w*11/243 := by
      rw [end_fund,neg_mul]
    simp only [List.length_cons,Nat.cast_succ,hf,avg_sub,avg_mul,avg_const]
    linarith


theorem priceFloor {f : Read} {t : ℚ} (h : Closed f B i l n t)
    (hs : ∃ s, ready f s) : -beta*n ≤ t := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨r,_,hp⟩ := h _ hs
  obtain ⟨o,k,m,_,ho,he⟩ := hp _ (fun _ => rfl)
  have hh : m ≤ n := by clear * - ho; induction ho <;> omega
  norm_num [beta] at he ⊢
  linarith [Nat.cast_nonneg (α := ℚ) k,show (m:ℚ) ≤ n by exact_mod_cast hh]

/-- Cost of a paired sweep on one block. All outputs have at most one nominal
direction per input token, even before restriction or rank cleanup. -/
theorem Tiles.price (B : Columns) (h : Tiles Z j l r d a k)
    (hr : Fresh (draw F Z) r (fun _ => none)) :
    ∃ price : Ω → ℚ, (∀ x, Closed (F x) B j l r.length (price x)) ∧
      avg price + beta*d ≤ c*r.length + e*d + 3 := by
  have he (x : Ω) : Closed (F x) B j [] 0 0 := fun s hs => ⟨s,hs,empty _ _ _ _⟩
  have hp : avg (fun _ : Ω => present (none : Q)) = 0 := by rw [avg_const]; rfl
  have hh := h.begin_run (B := B) (q := fun _ => none)
    (by simp [Far,Valid]) (by rw [hp]; norm_num)
  obtain ⟨t,ht,ht'⟩ := h.play (n := 0) (p := fun _ => 0) (s := []) (i := j) rfl
    (fun x => (he x).nothing) (fun _ x => (he x).seal) hr (by rw [hp]; norm_num)
    (fun _ x s hs => (he x s hs).mono (by norm_num))
  refine ⟨t,by simpa using ht,?_⟩
  rw [avg_const] at ht'
  rw [hp] at hh
  linarith


end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
