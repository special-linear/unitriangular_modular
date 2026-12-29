module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.PairEnd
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


variable {u : Col}

theorem invisible_two (h : Valid q j) (hz : f z = 0) (hu : Same z u)
    (hs : ready f s) (a : Prop) (ht : a → Seen f B (j+2) q s) :
    ∃ r, ready f r ∧ Pack f B j [z,u] r s 1 (-beta) false ∧
      (a → Seen f B j q r) := by
  have he : f u = 0 := by
    obtain ⟨b,_,rfl⟩ := hu
    rw [map_smul,hz,smul_zero]
  have aux {k : ℕ} (h : Valid q k) (s : Sum) (hs : ready f s)
      (z : Col) (hz : f z = 0) (ht : a → Seen f B (k+1) q s) :
      ∃ v, v ≠ 0 ∧ s.Y k + v ≠ 0 ∧ ready f (step B k z s v) ∧
        (a → Seen f B k q (step B k z s v)) := by
    by_cases ha : a
    · obtain ⟨v,hv,hx,hr,hu⟩ := carry_blank h hz hs (ht ha)
      exact ⟨v,hv,hx,hr,fun _ => hu⟩
    obtain ⟨v,hv,hx⟩ := clean (s.Y k)
    exact ⟨v,hv,hx,by rwa [ready,phase,hz,mul_zero,add_zero],fun h => (ha h).elim⟩
  obtain ⟨w,hw,hx,hr,hr'⟩ := aux (h.after (Nat.lt_succ_self _)).1 s hs u he ht
  obtain ⟨v,hv,hy,hl,hl'⟩ := aux h _ hr z hz hr'
  refine ⟨_,hl,?_,hl'⟩
  simpa [paid,hx,hy] using (smooth f B j z u s v w hv hw hs hr hl).keep f B hu

theorem Prefix.dark (h : Prefix f B i l n c q) (hz : f z = 0) (hu : Same z u)
    (hc : Closed f B i l n (endCost B (i+l.length) q c)) :
    Prefix f B i (l++[z,u]) (n+1) (endCost B (i+l.length) q c-beta) q := by
  have he : i+(l++[z,u]).length = i+l.length+2 := by simp [add_assoc]
  obtain ⟨hv,hf⟩ := h.valid.after (show i+l.length < i+(l++[z,u]).length by omega)
  apply distant hv hf
  · intro s hs
    obtain ⟨r,hr,hp,_⟩ := invisible_two h.valid hz hu hs False (by simp)
    simpa [sub_eq_add_neg] using (hc r hr).thenPack hp
  rw [he]
  intro s hs ht
  obtain ⟨r,hr,hp,hg⟩ := invisible_two h.valid hz hu hs True (fun _ => ht)
  exact ((h.test r hr (hg trivial)).thenPack hp).mono (by linarith)

theorem Closed.double (h : Closed f B i l n c) (hz : f z ≠ 0) (hu : Same z u) :
    Closed f B i (l++[z,u]) (n+1) (c+(1-beta)) := by
  have he : f u ≠ 0 := by
    obtain ⟨b,hb,rfl⟩ := hu
    rw [map_smul,smul_eq_mul]; exact mul_ne_zero hb hz
  intro s hs
  obtain ⟨r,hr,ht⟩ := together f B (i+l.length) z u s hs hz he
  exact (h r hr).thenPack (ht.keep f B hu)

theorem Prefix.drop (h : Prefix f B i l n c q) (hc : Closed f B i l n (endCost B (i+l.length) q c))
    (hu : Same z u) :
    Prefix f B i (l++[z,u]) (n+1) (endCost B (i+l.length) q c+(nz (f z):ℚ)-beta)
      (if f z = 0 then q else none) := by
  by_cases hz : f z = 0
  · simpa [nz,hz] using h.dark hz hu hc
  simpa [nz,hz,sub_eq_add_neg,add_assoc] using (hc.double hz hu).nothing

theorem Prefix.triple (h : Prefix f B i l n c (some p)) (hn : p.loc+1 ≠ i+l.length)
    (hz : f z ≠ 0) (hu : f u ≠ 0) {t : Col} (ht : Same u t)
    (hl : link B p (i+l.length) (f z) (B (i+l.length)) ≠ 0 ∨
      link B p (i+l.length) (f u) (B (i+l.length+1)) ≠ 0) :
    Closed f B i (l++[z,u,t]) (n+2) (c+(1+beta)) := by
  intro s hs
  obtain ⟨r,hr,hp|⟨hp,he⟩⟩ := Conflict.triple f B _ z u t s p hs hz hu ht hl
  · exact ((h.rest hn r hr).thenPack hp).mono (by norm_num [beta])
  exact ((h.score hn hr he).thenPack hp).mono (by linarith)

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
