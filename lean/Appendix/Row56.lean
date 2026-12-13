import Appendix.RC56B00
import Appendix.RC56B01
import Appendix.RC56B02
import Appendix.RC56B03
import Appendix.RC56B04
import Appendix.RC56B05
import Appendix.RC56B06
import Appendix.RC56B07
import Appendix.RC56B08
import Appendix.RC56B09
import Appendix.RC56B10
import Appendix.RC56B11
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,Bool.and_self]
private theorem path_total : total (@pathDist 56)=29260 := by
  change total (fun x y : Fin 56=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 56 (11,44) (10,44) (10,44) (12,44) 22972 11796 22960 12081 4 99 := by
  apply certify_crossing sample 22960 12081 4 99 (by decide)
    ((11,44) : Chord 56) ((11,44) : Chord 56) ((10,44) : Chord 56) ((10,44) : Chord 56) ((12,44) : Chord 56)
  · rfl
  · rw [←value_eq _ (by change 11+1<44;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 11+1<44;decide) (by change 10+1<44;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 10+1<44;decide) (by change 12+1<44;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N56
