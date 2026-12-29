module

public import BinaryTiles
public import ExactDiameters.Binary.Tower.MaskExhaust

/-! # Equivalence of the compact boundary scan -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Tiles

variable {large : Bool} {t : Nat}

theorem restore (a : Array W) (i : Nat) : ((a.map UInt64.toNat)[i]!).toUInt64 = a[i]! := by
  by_cases h : i < a.size
  · simp [getElem!_pos, h, Nat.toUInt64]
  rw [getElem!_neg _ _ (by simpa using h),getElem!_neg a i h]
  rfl

theorem mask_eq (p : Panel large) (c v : W) :
    mask (shrink large p) c v = enabled large p c v := by
  simp only [shrink,mask,restore,enabled]

theorem tile_eq (h : W) : (cache large t)[panelIndex large h]! =
    shrink large (getPanel large (panels large t) h) := by
  have hh : panelIndex large h < panelCount large := panel_index_lt large h
  simp [cache,getPanel,panels,hh,getElem!_pos]

theorem select_eq (h u : W) :
    select large (cache large t) h u = collect large (panels large t) h u := by
  simp only [select,tile_eq,mask_eq,collect]
  simp [shrink]

theorem scan_eq (f : W → W → W → W → Bool) :
    scan large (cache large t) f = borders large (panels large t) f := by
  funext i
  simp only [scan,select_eq,borders]

theorem upper_eq (a : ByteArray) (keys : List Nat) (b : Tests) (t d : Nat) :
    upper a keys b t d = upper11Check a keys b t d := by
  rw [upper,scan_eq]
  rfl

end Tiles

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
