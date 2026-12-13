import Appendix.RC21B00
import Appendix.RC21B01
import Appendix.RC21B02
import Appendix.RC21B03
import Appendix.RC21B04
import Appendix.RC21B05
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N21
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,Bool.and_self]
private theorem path_total : total (@pathDist 21)=1540 := by
  change total (fun x y : Fin 21=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 21 (4,16) (3,17) (4,16) (3,16) 1106 587 1105 595 1 9 := by
  apply certify_crossing sample 1105 595 1 9 (by decide)
    ((4,16) : Chord 21) ((4,16) : Chord 21) ((3,17) : Chord 21) ((4,16) : Chord 21) ((3,16) : Chord 21)
  · rfl
  · rw [←value_eq _ (by change 4+1<16;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 4+1<16;decide) (by change 3+1<17;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 4+1<16;decide) (by change 3+1<16;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N21
