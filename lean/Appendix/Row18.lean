import Appendix.RC18B00
import Appendix.RC18B01
import Appendix.RC18B02
import Appendix.RC18B03
import Appendix.RC18B04
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N18
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,Bool.and_self]
private theorem path_total : total (@pathDist 18)=969 := by
  change total (fun x y : Fin 18=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 18 (3,14) (3,13) (3,13) (3,15) 678 370 675 389 3 22 := by
  apply certify_crossing sample 675 389 3 22 (by decide)
    ((3,14) : Chord 18) ((3,14) : Chord 18) ((3,13) : Chord 18) ((3,13) : Chord 18) ((3,15) : Chord 18)
  · rfl
  · rw [←value_eq _ (by change 3+1<14;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 3+1<14;decide) (by change 3+1<13;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 3+1<13;decide) (by change 3+1<15;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N18
