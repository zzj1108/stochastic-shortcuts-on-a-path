import Appendix.RC32B00
import Appendix.RC32B01
import Appendix.RC32B02
import Appendix.RC32B03
import Appendix.RC32B04
import Appendix.RC32B05
import Appendix.RC32B06
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,Bool.and_self]
private theorem path_total : total (@pathDist 32)=5456 := by
  change total (fun x y : Fin 32=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 32 (6,25) (5,25) (5,25) (7,25) 4113 2154 4107 2238 1 15 := by
  apply certify_crossing sample 4107 2238 1 15 (by decide)
    ((6,25) : Chord 32) ((6,25) : Chord 32) ((5,25) : Chord 32) ((5,25) : Chord 32) ((7,25) : Chord 32)
  · rfl
  · rw [←value_eq _ (by change 6+1<25;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 6+1<25;decide) (by change 5+1<25;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 5+1<25;decide) (by change 7+1<25;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N32
