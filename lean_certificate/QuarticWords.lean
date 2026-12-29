module

public import WordFrames
public import FrameDrive

/-! # Matrix products modulo four on machine words -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

namespace SizeSeven

def modFourProducts : Relay.Arithmetic (E 3) :=
  ⟨fun b u => wordRow b u, fun b u => wordBlock b u, fun b u => wordCol b u,
    fun b u => wordMul (by decide) b u⟩

def modFourOps : Ops 5 3 (E 3) :=
  {ops 3 with
    col := fun b => columnCode b
    row := fun b => rowCode b
    block := fun b => blockCode b
    inv := fun b => wordInverse (by decide) b
    flip := fun s b => wordSign s b
    mul := modFourProducts.mul}

end SizeSeven

namespace SizeEight

def modFourProducts : Relay.Arithmetic (E 3) :=
  ⟨fun b u => wordRow b u, fun b u => wordBlock b u, fun b u => wordCol b u,
    fun b u => wordMul (by decide) b u⟩

def modFourOps : Ops 6 3 (E 3) :=
  {ops 3 with
    col := fun b => columnCode b
    row := fun b => rowCode b
    block := fun b => blockCode b
    inv := fun b => wordInverse (by decide) b
    flip := fun s b => wordSign s b
    mul := modFourProducts.mul}

end SizeEight

/-- The arithmetic differs from the general column scan only in its
implementation of multiplication, inversion and the coordinate maps. -/
def Relay.Cluster.wordCheck (layers : Nat) (inner : List Nat) :=
  Relay.Cluster.range SizeSeven.modFourOps SizeEight.modFourOps
    SizeSeven.modFourProducts SizeEight.modFourProducts (SizeEight.adjacent 3)
    (Relay.Cluster.quartic 3) 30 39 26 layers [] [13,12,11,10,9] inner

end UnitriangularModularDiameter.Exact.Frames
