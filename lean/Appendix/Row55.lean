import Appendix.RC55B00
import Appendix.RC55B01
import Appendix.RC55B02
import Appendix.RC55B03
import Appendix.RC55B04
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N55
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,Bool.and_self]
private theorem path_total : total (@pathDist 55)=27720 := by
  change total (fun x y : Fin 55=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 55 (11,43) (10,44) (11,43) (10,43) 21744 11121 21743 11176 1 56 := by
  apply certify_crossing sample 21743 11176 1 56 (by decide)
    ((11,43) : Chord 55) ((11,43) : Chord 55) ((10,44) : Chord 55) ((11,43) : Chord 55) ((10,43) : Chord 55)
  · rfl
  · rw [←value_eq _ (by change 11+1<43;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 11+1<43;decide) (by change 10+1<44;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 11+1<43;decide) (by change 10+1<43;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N55
