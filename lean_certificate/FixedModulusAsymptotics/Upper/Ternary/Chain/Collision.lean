module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Actions
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Chain

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Conflict Pending.Graph

variable {f g : Read} {B C : Columns} {i j n : ℕ} {u U z : Col} {l : List Col}
    {d d' : Data} {x y : R} {price : ℚ} {sealed : Bool}


theorem finishZ {t w : Col} {A K y' : R} (h : Prefix g C i l n price d.q)
    (hj : i+l.length = j)
    (hz : g z = second (d.state j) A x y) (ht : g t = y') (hy : y' ≠ 0) (hw : Same t w)
    (hl : ∀ p, d.q = some p → g z ≠ 0 → p.r*form C p.loc j (C j) = coeff (d.state j) A x y)
    (hk : ∀ p, d.q = some p → p.r*form C p.loc j (C (j+1)) = K) :
    Closed g C i (l++[z,t,w]) (n+2) (price+feeZ (d.state j) A K x y y'-beta) := by
  subst j
  let j := i+l.length
  have hn := ne_of_eq_of_ne ht hy
  by_cases hv : g z = 0
  · have hh := (h.hide hv).double hn hw
    rw [back_end] at hh
    simp only [feeZ,hz.symm,hv,ite_true]
    intro s hs
    simpa only [List.append_assoc,List.singleton_append] using
      (hh s hs).mono (show price + back (d.state j) + (1-beta) ≤
        price + (back (d.state j) + 1)-beta by linarith)
  have he : second (d.state j) A x y ≠ 0 := ne_of_eq_of_ne hz.symm hv
  by_cases ha : near j d.q = true
  · obtain ⟨p,hp⟩ : ∃ p, d.q = some p := by
      cases h' : d.q with
      | none => simp [h',near] at ha
      | some p => exact ⟨p,rfl⟩
    have hu : p.loc+1 = j := by simpa [near,hp] using ha
    have hh := ((h.near p hp hu).pair hv).double hn hw
    have hc : price+beta+(1-beta) = price+feeZ (d.state j) A K x y y'-beta := by
      have hh' : ((d.state j).pending && (d.state j).adj) = true := by
        simp [Data.state,hp,near,hu]
      simp only [feeZ,he,ite_false,hh',ite_true]; ring
    rw [hc] at hh
    simpa [j] using hh
  have hh := (terminal_pair h z hw).2.1
  have hc : charge C j d.q (g z) (g t) = feeZ (d.state j) A K x y y' := by
    have h1 : (d.state j).adj = false := Bool.eq_false_iff.mpr ha
    have ht' : covers C j d.q (g z) (g t) =
        ((d.state j).pending && decide
          (second (d.state j) A x y + coeff (d.state j) A x y ≠ 0 ∨ y' + K ≠ 0)) := by
      cases hp : d.q with
      | none => simp [covers,Data.state,hp]
      | some p =>
        have hh : p.loc+1 ≠ j := by simpa [near,hp] using ha
        have h2 : (d.state j).pending = true := by simp [Data.state,hp]
        rw [covers,ite_eq_right hv,h2,Bool.true_and]
        simp only [hh,false_or,hn,ne_eq,not_false_eq_true,true_and,link]
        rw [hl p hp hv,hk p hp,hz,ht]
    simp only [charge,feeZ,nz,hv,hn,he,h1,Bool.and_false,Bool.false_eq_true,ite_false,
      Nat.cast_one,ht',ind]
    split <;> norm_num [Pending.w,beta]
  rw [hc] at hh
  exact hh


theorem DoneAt.SZ (hd : DoneAt f g B i u U l n price d false sealed)
    (hj : i+l.length = j) (h : Good d j) (hb : Tri B) (hx : f z = x)
    (hy : g z - x*d.h = y) {v : Col} (hf : f v = 0)
    {r : R} (hg : g v = r) (hr : r ≠ 0) {w : Col} (hw : Same v w) :
    let A := d.L (B j)
    let K := d.L (B (j+1))
    DoneAt f g B i u U (l++[z,v,w]) (n+2)
      (price+feeZ (d.state j) A K x y r-beta) (marked 0) false true := by
  subst j
  let j := i+l.length
  let s := d.state j
  intro A K a _
  obtain ⟨b,hb'⟩ := allowed_some (resets s x y)
  obtain ⟨he,ht,hv,hw',hu⟩ := scalar_choices d.m d.q.isSome (near j d.q) (d.D 0) A x y b hb'
  let c := prior s A x y b
  let t := chooseT s A x y b
  obtain ⟨o,w0,Y,P,H,hY,hg',hl,hp⟩ := hd c he
  have hh : g (tailCol (f z) z w0) = second s A x y := by
    change y-x*c = second s A x y at hw'
    rw [tailCol,hx,map_sub,map_smul,smul_eq_mul,hg' rfl,← hw',← hy]; ring
  have ht' : signOK (f z) t := by rw [hx]; exact ⟨ht,hv⟩
  have hwf : f w = 0 := by obtain ⟨k,_,rfl⟩ := hw; simp [hf]
  have hwg : g w ≠ 0 := by obtain ⟨k,hk,rfl⟩ := hw; simp [hg,hr,hk]
  obtain ⟨t1,t2,h1,h2,hc⟩ := twoSigns _ _ (a - g (advanceY (f z) t z w0))
    (ne_of_eq_of_ne hg hr) hwg
  have H1 := (H.push z t ht').push v t1 (by simp [hf,signOK,h1])
  have H2 := H1.push w t2 (by simp [hwf,signOK,h2])
  have he1 : i+(l++[z]).length = j+1 := by simp [j,add_assoc]
  have he2 : i+(l++[z,v]).length = j+2 := by simp [j,add_assoc]
  have he3 : i+(l++[z,v,w]).length = j+3 := by simp [j,add_assoc]
  simp only [hf,hwf,he1,he2,List.append_assoc,List.cons_append,List.nil_append] at H2
  have h0 (a : R) (z u : Col) : g (advanceY 0 a z u) = g u + a*g z := by
    simp [advanceY,tailCol]
  refine ⟨_,_,_,_,H2,?_,?_,by simp [marked],?_⟩
  · rw [he3]; exact advanced hb (advanced hb (advanced hb hY _ _) _ _) _ _
  · intro _
    rw [h0,h0,add_assoc,hc]; change _ = 0 + a; ring
  intro C hc'
  obtain ⟨⟨⟨hc',hc0⟩,hc1⟩,_⟩ := hc'
  obtain ⟨he,ho,_⟩ := hp C hc'
  rw [hx] at hc0
  have hm : i+o.length = j := by rw [H.size]
  have hx' (p : Last ℕ) (hp : d.q = some p) :
      p.r*form C p.loc j (C (j+1)) = K := by
    have hu := he (C (j+1))
    rw [hp,line] at hu
    rw [hu,hc1,tailCol,zero_smul,sub_zero]
  have hZ := finishZ ho hm hh hg hr hw (by
    intro p hp hg
    exact next_test h x y b hl he hc0 hp (ne_of_eq_of_ne hh.symm hg)) hx'
  rw [show tailCol 0 v (advanceY (f z) t z w0) = v by simp [tailCol],
      show tailCol 0 w (advanceY 0 t1 v (advanceY (f z) t z w0)) = w by simp [tailCol]]
  exact ⟨fun _ => rfl,hZ.nothing,fun _ => hZ⟩


end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
