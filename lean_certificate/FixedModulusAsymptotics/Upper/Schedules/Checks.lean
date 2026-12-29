module

public meta import FixedModulusAsymptotics.Upper.Schedules.Certificate
public import FixedModulusAsymptotics.Upper.Schedules.Certificate

/-! # Checked witnesses for the ten finite path estimates

Each file supplies the local schedules and the potential bounds. The native
evaluator is used only for the closed Boolean checks.
-/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Paths

def c10 : Cert := Cert.read 10 1 6 2 17 2 (include_str "../../certificates/U10.txt")
theorem check10 : c10.valid = true := by native_decide

def c11 : Cert := Cert.read 11 5 12 1 25 181 (include_str "../../certificates/U11.txt")
theorem check11 : c11.valid = true := by native_decide

def c12 : Cert := Cert.read 12 3 20 2 26 4 (include_str "../../certificates/U12.txt")
theorem check12 : c12.valid = true := by native_decide

def c13 : Cert := Cert.read 13 2 5 1 36 367 (include_str "../../certificates/U13.txt")
theorem check13 : c13.valid = true := by native_decide

def c14 : Cert := Cert.read 14 2 21 3 37 6 (include_str "../../certificates/U14.txt")
theorem check14 : c14.valid = true := by native_decide

def c15 : Cert := Cert.read 15 2 25 4 37 38 (include_str "../../certificates/U15.txt")
theorem check15 : c15.valid = true := by native_decide

def c16 : Cert := Cert.read 16 3 44 4 50 14 (include_str "../../certificates/U16.txt")
theorem check16 : c16.valid = true := by native_decide

def c17 : Cert := Cert.read 17 4 11 1 64 2193 (include_str "../../certificates/U17.txt")
theorem check17 : c17.valid = true := by native_decide

def c19 : Cert := Cert.read 19 2 7 1 9 35 (include_str "../../certificates/U19.txt")
theorem check19 : c19.valid = true := by native_decide

def c23 : Cert := Cert.read 23 1 4 1 11 11 (include_str "../../certificates/U23.txt")
theorem check23 : c23.valid = true := by native_decide

end UnitriangularModularDiameter.FixedModulus.Paths
