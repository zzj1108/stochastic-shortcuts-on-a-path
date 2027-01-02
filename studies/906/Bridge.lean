import P904
import P905

namespace S905
-- Read the same single-lap indicators and the same odd pentagon incidences.
structure Alignment (a : S904.Census) (b : Census) where
  sameSingle : (a.us.map S904.entire).Perm (b.vs.map Tri.single)
  sameTurns : S904.total a.ts S904.oddReadings=5*Z b

theorem link {a : S904.Census} {b : Census} (m : Alignment a b) :
    S904.S a=S b ∧ a.Z=Z b := by
  have k := S904.permSum _ _ m.sameSingle
  have h := m.sameTurns
  rw [a.five] at h
  exact ⟨k,by omega⟩

def importPrior {a : S904.Census} {b : Census} (m : Alignment a b) : Prior b where
  H := S904.H a
  L := S904.L a
  P := a.P
  charge := by
    rw [← (link m).2]
    exact (S904.fromCounts a).2.2
  score := by
    rw [← (link m).1]
    exact (S904.main a).2

theorem combined {a : S904.Census} {b : Census} (m : Alignment a b) :
    3*S904.S a≤715*a.Z ∧ S904.S a≤95072254 ∧
    1040034996000≤12*S904.H a+1165*S904.L a+344100*a.P ∧
    12857207936≤4*S904.H a+7*S904.L a+300*a.P := by
  refine ⟨?_,?_,bounds (importPrior m)⟩
  · rw [(link m).1,(link m).2]
    have := density b
    omega
  · rw [(link m).1]
    exact (absolute b).1

theorem trigger {a : S904.Census} {b : Census} (m : Alignment a b)
    (h : 12*S904.H a+1165*S904.L a<1040034996000 ∨
      4*S904.H a+7*S904.L a<12857207936) : 1≤a.P :=
  test (importPrior m) h
end S905

#print axioms S905.link
#print axioms S905.combined
#print axioms S905.trigger
