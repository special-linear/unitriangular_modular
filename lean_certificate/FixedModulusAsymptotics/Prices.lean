module

public import FixedModulusAsymptotics.Amortization
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false


namespace Prices

/-- B1–B6. The four options are the critical cut, the direct sweep, the
zero mask and the best of the three masks. T is twice the cut plus its
cross rank, H the total offset weight. Endpoint errors go into K. -/
def binary : Menu := fun n P =>
  (∃ T : ℝ, P 1 (4*T/3) ∧
    (T ≤ 1119*n/800 ∨ ∃ w H b d e : ℝ,
      P 1 (2*n-w) ∧ P 2 (4*n-H) ∧ b+d ≤ w ∧ e ≤ min d (w/3) ∧
      P 2 (4*n-(T-2*b-3*e-H)/3)))

theorem binary_price : Affordable binary (373/200) := by
  rintro n P hn ⟨T,ht,h⟩
  by_cases hT : T ≤ 1119*n/800
  · exact ⟨1,_,ht,le_rfl,by norm_num; linarith⟩
  obtain ⟨w,H,b,d,e,hs,hz,hb,he,hp⟩ := h.resolve_left hT
  by_cases hw : 27*n/200 ≤ w
  · exact ⟨1,_,hs,le_rfl,by norm_num; linarith⟩
  by_cases hh : 54*n/200 ≤ H
  · exact ⟨2,_,hz,by decide,by norm_num; linarith⟩
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
  have : 2*b+3*e ≤ 7*w/3 := by linarith
  exact ⟨2,_,hp,by decide,by norm_num; linarith⟩

/-- M3.1–3.3, retaining the residual support after the direct sweep. -/
def field3 : Menu := fun n P =>
  ∃ T D : ℝ, P 1 (2*n-2*T/3) ∧ P 2 (3*n+2*T/3-D/9) ∧
    P 3 (5*n-2*T/3+2/3*(T/3+2*D/3))

theorem field3_price : Affordable field3 (291/176) := by
  rintro n P hn ⟨T,D,hs,hp,hsp⟩
  by_cases h : 2*n-2*T/3 ≤ 291*n/176
  · exact ⟨1,_,hs,le_rfl,by norm_num; linarith⟩
  by_cases h' : 3*n+2*T/3-D/9 ≤ 291*n/88
  · exact ⟨2,_,hp,by decide,by norm_num; linarith⟩
  exact ⟨3,_,hsp,by decide,by norm_num; linarith⟩

/-- Sections 5–7 of the ternary note. The prices already include
16/125 times the loss of doubles. -/
def tokens : Menu := fun n P =>
  ∃ R d : ℝ, 0 ≤ d ∧ P 2 (3*n+437/1125*R+5324/10125*d) ∧
    P 3 (5*n-992/3125*R-431/1000*d)

theorem token_price : Affordable tokens (81409/50631) := by
  rintro n P hn ⟨R,d,hd,hp,hdp⟩
  by_cases h : 3*n+437/1125*R+5324/10125*d ≤ 2*(81409/50631)*n
  · exact ⟨2,_,hp,by decide,by norm_num; linarith⟩
  exact ⟨3,_,hdp,by decide,by norm_num; linarith⟩

/-- M4.1–2. Work from right to left with the gains X,Y,Z.
All bounds use the ideal prices, with a bounded endpoint allowance. -/
def intervals : Menu := fun n P =>
  P 1 (2*n-n/26) ∨ ∃ s u v a b X Y Z : ℝ,
    n = s+u+v ∧ 0 ≤ v ∧ 0 ≤ a ∧ a+b ≤ n/26 ∧ v ≤ Z ∧
    4*u-4*b-2*v-n/26+Z ≤ 3*Y ∧ 4*s-4*a-2*u-2*v-n/26+Y+Z ≤ 3*X ∧
    3*s-4*a ≤ 3*X ∧ P 2 (4*n-(X+Y+Z)+(s+u)+a+b)

theorem interval_price : Affordable intervals (51/26) := by
  rintro n P hn (hs|⟨s,u,v,a,b,X,Y,Z,he,hv,ha,hab,hz,hy,hx,hx',hp⟩)
  · exact ⟨1,_,hs,le_rfl,by norm_num; linarith⟩
  have h : X+Y-3/5*Z ≥ 6/5*(s+u-v)-4/3*a-8/5*b-3/5*(n/26) := by
    linarith only [hy,hx,hx']
  have : n+2*(n/26) ≤ X+Y+Z+v-a-b := by linarith only [he,hv,ha,hab,hz,h]
  exact ⟨2,_,hp,by decide,by norm_num; linarith⟩

/-- M5. Charge one quarter per remaining support position. The mean direct
price and the mean support loss are for the same random choice, so the
mean adjusted cost includes both savings. -/
def field5 : Menu := fun n P =>
  ∃ T D : ℝ, P 1 (2*n-2*T/5-(1/4)*(2/5)*(T-D)) ∧
    P 2 (7*n/2+4*T/5-4*D/25)

theorem field5_price : Affordable field5 (67/36) := by
  rintro n P hn ⟨T,D,hs,hp⟩
  by_cases h : 2*n-2*T/5-(1/4)*(2/5)*(T-D) ≤ 67*n/36
  · exact ⟨1,_,hs,le_rfl,by norm_num; linarith⟩
  exact ⟨2,_,hp,by decide,by norm_num; linarith⟩

/-- M6.1–3. W counts product windows in expectation. -/
def parity : Menu := fun n P =>
  ∃ F W B s : ℝ, B ≤ n-W ∧ 3*W/4 ≤ s ∧
    P 1 (2*n+F/2-(2*F-n)/4+W/8) ∧ P 2 (5*n+B-s/2)

theorem parity_price : Affordable parity (123/52) := by
  rintro n P hn ⟨F,W,B,s,hb,ho,hs,hp⟩
  by_cases h : W ≤ 12*n/13
  · exact ⟨1,_,hs,le_rfl,by norm_num; linarith⟩
  exact ⟨2,_,hp,by decide,by norm_num; linarith⟩

/-- M7.1–3. Use a potential of 60 per remaining support position.
In the last branch its expected decrease exceeds n. -/
def field7 : Menu := fun n P =>
  ∃ T D : ℝ, P 2 (11*n/3+10*T/3) ∧ P 1 (2*n-6*D/49) ∧
    P 1 (3*n-60*(2/7)*(T-D))

theorem field7_price : Affordable field7 (1007/504) := by
  rintro n P hn ⟨T,D,hp,hs,hf⟩
  by_cases h : T ≤ 2*n/25
  · exact ⟨2,_,hp,by decide,by norm_num; linarith⟩
  by_cases h' : n/50 ≤ D
  · exact ⟨1,_,hs,le_rfl,by norm_num; linarith⟩
  exact ⟨1,_,hf,le_rfl,by norm_num; linarith⟩

def oddCount : Menu := fun n P =>
  ∃ A : ℝ, P 1 (11*n/4-A) ∧ P 2 (5*n+A)

theorem odd_price : Affordable oddCount (31/12) := by
  rintro n P hn ⟨A,hs,hp⟩
  by_cases h : n/6 ≤ A
  · exact ⟨1,_,hs,le_rfl,by norm_num; linarith⟩
  exact ⟨2,_,hp,by decide,by norm_num; linarith⟩

end Prices

end UnitriangularModularDiameter.FixedModulus
