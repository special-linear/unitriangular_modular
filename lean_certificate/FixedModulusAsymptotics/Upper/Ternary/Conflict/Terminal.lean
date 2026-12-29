module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.PassingPair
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

set_option maxHeartbeats 1000000

open Sweep.Three Pending

variable {f : Read} {B : Columns} {i j n n' : ℕ} {l l' : List Col}
  {s t : Sum} {c c' : ℚ} {q : Q} {p : Last ℕ} {z : Col}


variable {u t : Col}

def Sealed (f : Read) (B : Columns) (i : ℕ) (l : List Col) (n : ℕ) (c : ℚ) (q : Q) :=
  Prefix f B i l n c q ∧ Closed f B i l n c ∧ Far (i+l.length) q

theorem Closed.seal (h : Closed f B i l n c) : Sealed f B i l n c none :=
  ⟨h.nothing,h,by simp [Far]⟩

theorem Prefix.mono (h : Prefix f B i l n c q) (hc : c ≤ c') : Prefix f B i l n c' q := by
  have ha {j m : ℕ} {l : List Col} {a b : ℚ} (h : Accept f B j l m a) (hh : a ≤ b) :
      Accept f B j l m b := fun hr hp => (h hr hp).mono (by linarith)
  have he {j m : ℕ} {l : List Col} {a b : ℚ} (h : Closed f B j l m a) (hh : a ≤ b) :
      Closed f B j l m b := fun s hs => (h s hs).mono hh
  have hn : endCost B (i+l.length) q c ≤ endCost B (i+l.length) q c' :=
    add_le_add_left hc _
  refine ⟨h.valid,⟨ha h.plan.1 hn,?_⟩,fun hq => he (h.reset hq) hn,
    fun s hs ht => (h.test s hs ht).mono (by linarith),?_,
    fun s hs ht => (h.scoredGap s hs ht).mono (by linarith),fun s hs => (h.gap s hs).mono hc⟩
  · rcases h.plan.2 with hh|⟨l',u,k,hl,hk,hu,hh⟩
    · exact .inl (he hh hn)
    exact .inr ⟨l',u,k,hl,hk,hu,he hh (by linarith)⟩
  intro p hq hp
  obtain ⟨l',u,k,hl,hk,hu,hh⟩ := h.near p hq hp
  exact ⟨l',u,k,hl,hk,hu,ha hh (by linarith)⟩

theorem Prefix.rigid (h : Prefix f B i l n c q) (hn : Far (i+l.length) q) :
    Prefix f B i l n c q ∧ Flex f B i l n c := ⟨h,by simpa only [end_far hn] using h.plan⟩

theorem Prefix.unmatched (h : Prefix f B i l n c q) (hn : Far (i+l.length) q) (hz : f z ≠ 0) :
    Prefix f B i (l++[z]) (n+1) (c+(1-beta)) (some ⟨i+l.length,f z,hz,[]⟩) := by
  apply wait h hn hz (by simp)
  intro s hs ht hc v
  rw [Seen,test_some,form_start B _ _ le_rfl,hc] at ht
  simp at ht

theorem Prefix.hide (h : Prefix f B i l n c q) (hz : f z = 0) :
    Closed f B i (l++[z]) (n+1) (endCost B (i+l.length) q c) := by
  intro s hs
  obtain ⟨v,hv,hx⟩ := clean (s.Y (i+l.length))
  have hr : ready f (step B (i+l.length) z s v) := by
    rwa [ready,phase,hz,mul_zero,add_zero]
  simpa [paid,hx] using h.plan.1 hr (slot f B _ z s v hv hs)

theorem Prefix.sealPair (h : Prefix f B i l n c q)
    (hc : Closed f B i l n (endCost B (i+l.length) q c)) (hu : Same z u) :
    Sealed f B i (l++[z,u]) (n+1) (endCost B (i+l.length) q c+(nz (f z):ℚ)-beta)
      (if f z = 0 then q else none) := by
  have hh := h.drop hc hu
  by_cases hz : f z = 0
  · rw [ite_eq_left hz] at hh ⊢
    have hf := (h.valid.after (show i+l.length < i+(l++[z,u]).length by simp)).2
    refine ⟨hh,?_,hf⟩
    simp only [nz,hz,ite_true,Nat.cast_zero,add_zero]
    intro s hs
    obtain ⟨r,hr,hp,_⟩ := invisible_two h.valid hz hu hs False (by simp)
    simpa [sub_eq_add_neg] using (hc r hr).thenPack hp
  simpa [nz,hz,sub_eq_add_neg,add_assoc] using (hc.double hz hu).seal

def near (j : ℕ) : Q → Bool
  | none => false
  | some p => decide (p.loc+1 = j)

def covers (B : Columns) (j : ℕ) (q : Q) (x y : R) : Bool :=
  if x = 0 then false else
  match q with
  | none => false
  | some p => decide (p.loc+1 = j ∨
      y ≠ 0 ∧ (link B p j x (B j) ≠ 0 ∨ link B p j y (B (j+1)) ≠ 0))

def send (j : ℕ) (q : Q) (x y : R) : Q :=
  if y = 0 then if hx : x = 0 then q else if near j q then none else
    some ⟨j,x,hx,[]⟩ else none

def charge (B : Columns) (j : ℕ) (q : Q) (x y : R) :=
  (nz x : ℚ) + (nz y : ℚ) - w*ind (covers B j q x y) +
    (if x = 0 then beta*ind (near j q) else 0)

theorem end_near (B : Columns) (j : ℕ) (q : Q) (c : ℚ) :
    endCost B j q c = c + beta*ind (near j q) := by
  cases q <;> simp [near,endCost,Graph.adjacent,graph,ind]


theorem Sealed.mono (h : Sealed f B i l n c q) (hc : c ≤ c') : Sealed f B i l n c' q :=
  ⟨h.1.mono hc,fun s hs => (h.2.1 s hs).mono hc,h.2.2⟩

theorem abuts (h : Valid q j) : near (j+1) q = false := by
  cases q with
  | none => rfl
  | some p =>
    have := (h p rfl).1
    simp [near]; omega

theorem terminal_pair (h : Prefix f B i l n c q) (z : Col) (hu : Same u t) :
    Sealed f B i (l++[z,u,t]) (n+2) (c+charge B (i+l.length) q (f z) (f u)-beta)
      (send (i+l.length) q (f z) (f u)) := by
  let j := i+l.length
  have hj : i+(l++[z]).length = j+1 := by simp [j,add_assoc]
  have hl : l++[z,u,t] = (l++[z])++[u,t] := by simp
  by_cases hz : f z = 0
  · have hf := (h.valid.after (show i+l.length < i+(l++[z]).length by omega)).2
    have hh := (h.invisible hz).sealPair (by rw [end_far hf]; exact h.hide hz) hu
    rw [end_far hf,end_near] at hh
    rw [hl,send]
    simpa [charge,nz,hz,covers,ind,add_comm,add_assoc,add_left_comm] using hh
  by_cases hn : near j q = true
  · cases q with
    | none => simp [near] at hn
    | some p =>
      have he : p.loc+1 = i+l.length := of_decide_eq_true hn
      have hh := ((h.near p rfl he).pair hz)
      have hd := hh.nothing.sealPair (by rw [end_far (by simp [Far])]; exact hh) hu
      rw [end_far (by simp [Far])] at hd
      rw [hl]
      simp only [send,hz,dite_false,near,he,decide_true,ite_true,ite_self] at hd ⊢
      refine hd.mono ?_
      simp [charge,covers,nz,hz,he,ind,w,beta]
      linarith
  have hf : Far (i+l.length) q := by
    intro p hp he; cases hp
    apply hn; simp [near,j,he]
  by_cases hv : covers B (i+l.length) q (f z) (f u) = true
  · cases q with
    | none => simp [covers,hz] at hv
    | some p =>
      have he := hf p rfl
      simp only [covers,hz,ite_false,decide_eq_true_eq,he,false_or] at hv
      have hd := (h.triple he hz hv.1 hu hv.2).seal
      simp [send,charge,covers,hz,hv.1,he,hv.2,ind,nz,w]
      exact hd.mono (by linarith)
  have hh := h.unmatched hf hz
  have he : endCost B (i+(l++[z]).length) (some ⟨i+l.length,f z,hz,[]⟩) (c+(1-beta)) =
      c+1 := by
    rw [end_near,hj,show near (j+1) (some ⟨i+l.length,f z,hz,[]⟩) = true from
      decide_eq_true rfl]
    simp [ind]; ring
  have hd := hh.sealPair (hh.reset (by simp)) hu
  rw [he] at hd
  rw [hl]
  change near (i+l.length) q ≠ true at hn
  simpa [send,charge,hz,hv,hn,ind,nz,add_assoc] using hd


end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
