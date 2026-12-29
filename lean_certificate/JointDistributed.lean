module

public import JointStride

/-! # Checking middle squares in interleaved order -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {k q : Nat} {E F : Type} (o : Ops k q E) (z : Ops (k+1) q F)
    (w : Center.Interior E F) (u : Arithmetic E) (r : Coordinates E F)
    (c : Chart) (a : ByteArray) (target : Nat) (accept : F → Bool)

def distributed [BEq E] [BEq F] (ps : Plans (k+1) q F) (h : Search) (t n : Nat) :=
  let l := vectors ps t
  let d := catalog o z w r ps t h n
  let lv := probes r (l.filter (prefer o r))
  let ls := probes r l
  scatter (slice o z w u r c a target accept d lv ls) c.reps.size

theorem distributed_eq [BEq E] [BEq F] {ps : Plans (k+1) q F} {h : Search} {t n : Nat}
    (hs : distributed o z w u r c a target accept ps h t n = true) :
    check o z w u r c a target accept ps h t n 3 = true :=
  scatter_sound hs

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
