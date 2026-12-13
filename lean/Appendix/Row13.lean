import Appendix.RC13B00
import Appendix.RC13B01
import Appendix.RC13B02
import Appendix.RC13B03
import Appendix.RC13B04
import Appendix.RC13B05
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N13
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,Bool.and_self]
private theorem path_total : total (@pathDist 13)=364 := by
  change total (fun x y : Fin 13=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 13 (2,10) (1,10) (2,10) (1,9) 238 134 237 136 1 3 := by
  apply certify_crossing sample 237 136 1 3 (by decide)
    ((2,10) : Chord 13) ((2,10) : Chord 13) ((1,10) : Chord 13) ((2,10) : Chord 13) ((1,9) : Chord 13)
  · rfl
  · rw [←value_eq _ (by change 2+1<10;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 2+1<10;decide) (by change 1+1<10;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 2+1<10;decide) (by change 1+1<9;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N13
