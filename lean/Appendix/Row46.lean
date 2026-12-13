import Appendix.RC46B00
import Appendix.RC46B01
import Appendix.RC46B02
import Appendix.RC46B03
import Appendix.RC46B04
import Appendix.RC46B05
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,Bool.and_self]
private theorem path_total : total (@pathDist 46)=16215 := by
  change total (fun x y : Fin 46=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 46 (9,36) (8,36) (8,36) (9,37) 12583 6499 12582 6534 1 36 := by
  apply certify_crossing sample 12582 6534 1 36 (by decide)
    ((9,36) : Chord 46) ((9,36) : Chord 46) ((8,36) : Chord 46) ((8,36) : Chord 46) ((9,37) : Chord 46)
  · rfl
  · rw [←value_eq _ (by change 9+1<36;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 9+1<36;decide) (by change 8+1<36;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 8+1<36;decide) (by change 9+1<37;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N46
