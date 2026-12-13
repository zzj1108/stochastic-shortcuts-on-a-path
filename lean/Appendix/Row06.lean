import AppendixSpec
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Shortcuts.Appendix.N6
open Cert

theorem result : ConstantRow 6 (0,4) (1,5) 18 12 := by
  have s : profile (n:=6) (0,4) (1,5)=⟨18,12⟩ := by decide
  have all : ∀ a b c d : Fin 6, valid (a,b) (c,d)=true →
        (profile (a,b) (c,d)).solo≤18 ∧ (profile (a,b) (c,d)).joint≤12 := by decide
  refine ⟨by decide,s,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ v on off
  rw [s];exact boundScore _ _ _ _ (all a b c d v).1 (all a b c d v).2
#print axioms result
end Shortcuts.Appendix.N6
