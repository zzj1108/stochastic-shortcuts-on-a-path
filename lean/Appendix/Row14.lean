import Appendix.RC14B00
import Appendix.RC14B01
import Appendix.RC14B02
import Appendix.RC14B03
import Appendix.RC14B04
import Appendix.RC14B05
import Appendix.RC14B06
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N14
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,Bool.and_self]
private theorem path_total : total (@pathDist 14)=455 := by
  change total (fun x y : Fin 14=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 14 (2,10) (3,11) (2,10) (2,12) 304 173 300 178 4 9 := by
  apply certify_crossing sample 300 178 4 9 (by decide)
    ((2,10) : Chord 14) ((2,10) : Chord 14) ((3,11) : Chord 14) ((2,10) : Chord 14) ((2,12) : Chord 14)
  · rfl
  · rw [←value_eq _ (by change 2+1<10;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 2+1<10;decide) (by change 3+1<11;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 2+1<10;decide) (by change 2+1<12;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N14
