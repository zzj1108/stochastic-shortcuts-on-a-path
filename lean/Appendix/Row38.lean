import Appendix.RC38B00
import Appendix.RC38B01
import Appendix.RC38B02
import Appendix.RC38B03
import Appendix.RC38B04
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N38
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,Bool.and_self]
private theorem path_total : total (@pathDist 38)=9139 := by
  change total (fun x y : Fin 38=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 38 (7,30) (7,29) (7,29) (8,30) 6995 3641 6994 3665 1 25 := by
  apply certify_crossing sample 6994 3665 1 25 (by decide)
    ((7,30) : Chord 38) ((7,30) : Chord 38) ((7,29) : Chord 38) ((7,29) : Chord 38) ((8,30) : Chord 38)
  · rfl
  · rw [←value_eq _ (by change 7+1<30;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 7+1<30;decide) (by change 7+1<29;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 7+1<29;decide) (by change 8+1<30;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N38
