import AppendixSpec
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Shortcuts.Appendix.N4
open Cert

theorem result : ConstantRow 4 (0,2) (0,3) 4 3 := by
  have s : profile (n:=4) (0,2) (0,3)=⟨4,3⟩ := by decide
  have all : ∀ a b c d : Fin 4, valid (a,b) (c,d)=true →
        (profile (a,b) (c,d)).solo≤4 ∧ (profile (a,b) (c,d)).joint≤3 := by decide
  refine ⟨by decide,s,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ v on off
  rw [s];exact boundScore _ _ _ _ (all a b c d v).1 (all a b c d v).2
#print axioms result
end Shortcuts.Appendix.N4
