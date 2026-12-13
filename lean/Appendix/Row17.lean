import Appendix.RC17B00
import Appendix.RC17B01
import Appendix.RC17B02
import Appendix.RC17B03
import Appendix.RC17B04
import Appendix.RC17B05
import Appendix.RC17B06
import Appendix.RC17B07
import Appendix.RC17B08
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,Bool.and_self]
private theorem path_total : total (@pathDist 17)=816 := by
  change total (fun x y : Fin 17=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 17 (3,13) (2,13) (2,13) (4,14) 566 310 557 332 9 31 := by
  apply certify_crossing sample 557 332 9 31 (by decide)
    ((3,13) : Chord 17) ((3,13) : Chord 17) ((2,13) : Chord 17) ((2,13) : Chord 17) ((4,14) : Chord 17)
  · rfl
  · rw [←value_eq _ (by change 3+1<13;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 3+1<13;decide) (by change 2+1<13;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 2+1<13;decide) (by change 4+1<14;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N17
