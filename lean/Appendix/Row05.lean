import AppendixSpec
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Shortcuts.Appendix.N5
open Cert

theorem result : ConstantRow 5 (0,4) (0,3) 9 6 := by
  have s : profile (n:=5) (0,4) (0,3)=⟨9,6⟩ := by decide
  have all : ∀ a b c d : Fin 5, valid (a,b) (c,d)=true →
        (profile (a,b) (c,d)).solo≤9 ∧ (profile (a,b) (c,d)).joint≤6 := by decide
  refine ⟨by decide,s,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ v on off
  rw [s];exact boundScore _ _ _ _ (all a b c d v).1 (all a b c d v).2
#print axioms result
end Shortcuts.Appendix.N5
