module

public import SixDirect
public import ExactDiameters.Six.Scans.SieveCover

/-! # Fused reduction of the row and block formulas -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Direct

set_option autoImplicit false

open Sieve Fin.CommRing

variable {q : ℕ}

private theorem one (x y : R q) :
    head (q := q) (x.val + y.val) = x+y := rfl

private theorem two (x y a b : R q) :
    head (q := q) (x.val + y.val + a.val*b.val) = x+y+a*b := by
  apply Fin.ext
  simp only [head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod,Nat.mod_add_mod]

private theorem three (x y a b c d : R q) :
    head (q := q) (x.val + y.val + a.val*b.val + c.val*d.val) = x+y+a*b+c*d := by
  apply Fin.ext
  simp only [head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod,Nat.mod_add_mod]

private theorem four (x y a b c d e f : R q) :
    head (q := q) (x.val + y.val + a.val*b.val + c.val*d.val + e.val*f.val) =
      x+y+a*b+c*d+e*f := by
  apply Fin.ext
  simp only [head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod,Nat.mod_add_mod]

theorem coreOf_eq (b u : E q) : coreOf b u = core b u := by
  simp only [coreOf,core,one,two,three]

theorem rowOf_eq (b u : E q) : rowOf b u = turn b u := by
  simp only [rowOf,turn,one,two,three,four]

theorem lastOf_eq (b u : E q) : lastOf b u = last b u := by
  have two' (x a b : R q) :
      head (q := q) (x.val+a.val*b.val) = x+a*b := by
    apply Fin.ext
    simp only [head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod]
  have three' (x a b c d : R q) :
      head (q := q) (x.val+a.val*b.val+c.val*d.val) = x+a*b+c*d := by
    apply Fin.ext
    simp only [head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod,Nat.mod_add_mod]
  have four' (x a b c d e f : R q) :
      head (q := q) (x.val+a.val*b.val+c.val*d.val+e.val*f.val) = x+a*b+c*d+e*f := by
    apply Fin.ext
    simp only [head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod,Nat.mod_add_mod]
  simp only [lastOf,last,two',three',four']

theorem price_eq (c : Chart) (a : ByteArray) (u g : E q) :
    price c a u g = estimate c a (mul u g) := by
  rw [price,coreOf_eq,rowOf_eq]
  rfl

theorem sumRow_eq (q : ℕ) (t : Adds) (x y : ℕ) : sumRow q t x y = plus q t x y := by
  simp only [sumRow,plus,sq]

theorem assemble_eq {b : E q} (p : Lift q) (hb : col b = 0) :
    assemble p.build (inv (join q (block b) 0))
      (sumRow q (adds q) (turn p.build (inv (join q (block b) 0)))
        (inverseRow q (block b) (row b))) = mul p.build (inv b) := by
  rw [sumRow_eq]
  change assemble _ _ (plus _ _ (shift p _) _) = _
  rw [shift_eq hb]
  obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col (inv_zero hb)
  have hc : col (mul p.build (inv b)) = col p.build := by
    simp [col,mul,h0,h1,h2,h3,h4]
  simp only [col,push_inj] at hc
  obtain ⟨e0,e1,e2,e3,e4,_⟩ := hc
  have h (u back : E q) (h0 : p.build.a05 = u.a05) (h1 : p.build.a15 = u.a15)
      (h2 : p.build.a25 = u.a25) (h3 : p.build.a35 = u.a35) (h4 : p.build.a45 = u.a45)
      (hc : core p.build back = block u) :
      assemble p.build back (row u) = u := by
    simp only [core,block,push_inj] at hc
    obtain ⟨f0,f1,f2,f3,f4,f5,_⟩ := hc
    simp only [assemble,join,row,head_push,drop_push,h0,h1,h2,h3,h4,f0,f1,f2,f3,f4,f5]
  apply h _ _ e0.symm e1.symm e2.symm e3.symm e4.symm
  simp only [core,block,inv,join,head_push,drop_push,mul]

end UnitriangularModularDiameter.Exact.FoldedSix.Direct
