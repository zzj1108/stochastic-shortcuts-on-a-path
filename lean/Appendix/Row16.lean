import Appendix.RC16B00
import Appendix.RC16B01
import Appendix.RC16B02
import Appendix.RC16B03
import Appendix.RC16B04
import Appendix.RC16B05
import Appendix.RC16B06
import Appendix.RC16B07
import Appendix.RC16B08
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,Bool.and_self]
private theorem path_total : total (@pathDist 16)=680 := by
  change total (fun x y : Fin 16=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 16 (2,12) (3,13) (2,12) (4,13) 468 261 458 276 2 5 := by
  apply certify_crossing sample 458 276 2 5 (by decide)
    ((2,12) : Chord 16) ((2,12) : Chord 16) ((3,13) : Chord 16) ((2,12) : Chord 16) ((4,13) : Chord 16)
  · rfl
  · rw [←value_eq _ (by change 2+1<12;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 2+1<12;decide) (by change 3+1<13;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 2+1<12;decide) (by change 4+1<13;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N16
