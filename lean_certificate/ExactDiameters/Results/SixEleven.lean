module

public import ExactDiameters.Six.Scans.SharedBands
public import ExactDiameters.Six.Scans.TableScan
public import ExactDiameters.ElevenLabels
public import ExactDiameters.ElevenRim
public import ExactDiameters.ElevenLow
public import ExactDiameters.ElevenHigh
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
public import ExactDiameters.ProductChecks
public import ExactDiameters.Lower

/-! # Exact diameter in size six modulo eleven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open FoldedSix

theorem cover_6_mod_11 : Covers 5 11 31 (representativeKeys 6 11) := by
  have hk : representativeKeys 6 11 = [1898838770734328,1898864708158984,1898865351235661,1898890645640785,1905454705993470,1933389778250563,1933410999837025,1933413357784716,1933698883982112,1936840871821498,1971025624504613,1972218870170609,2006664724824281,2053819547720748] := by native_decide
  rw [hk]
  apply Packed.with_direct labels11 (by decide) (by decide)
    (Direct.append_checks Direct.elevenRim Direct.elevenLow) (Packed.Tables.check_sound Direct.elevenHigh)
  intro t hl hu
  by_cases h : t = 12
  · exact Or.inr ⟨1,by simp [h]⟩
  left
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil]
  omega

theorem upper_6_mod_11 : diameter 5 11 ≤ 30 :=
  diameter_le_of_cover cover_6_mod_11 products_6_mod_11

theorem diameter_6_mod_11 : diameter 5 11 = 30 :=
  le_antisymm upper_6_mod_11 lower_6_mod_11

end UnitriangularModularDiameter.Exact
