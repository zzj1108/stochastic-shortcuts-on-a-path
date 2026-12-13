import Appendix.RC12B00
import Appendix.RC12B01
import Appendix.RC12B02
import Appendix.RC12B03
import Appendix.RC12B04
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N12
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,Bool.and_self]
private theorem path_total : total (@pathDist 12)=286 := by
  change total (fun x y : Fin 12=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 12 (1,9) (2,10) (1,9) (3,9) 184 106 181 111 3 8 := by
  apply certify_crossing sample 181 111 3 8 (by decide)
    ((1,9) : Chord 12) ((1,9) : Chord 12) ((2,10) : Chord 12) ((1,9) : Chord 12) ((3,9) : Chord 12)
  · rfl
  · rw [←value_eq _ (by change 1+1<9;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 1+1<9;decide) (by change 2+1<10;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 1+1<9;decide) (by change 3+1<9;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N12
