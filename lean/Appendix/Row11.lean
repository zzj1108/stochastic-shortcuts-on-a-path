import Appendix.RC11B00
import Appendix.RC11B01
import Appendix.RC11B02
import Appendix.RC11B03
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N11
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,Bool.and_self]
private theorem path_total : total (@pathDist 11)=220 := by
  change total (fun x y : Fin 11=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 11 (2,8) (1,9) (2,8) (1,8) 139 78 138 80 1 3 := by
  apply certify_crossing sample 138 80 1 3 (by decide)
    ((2,8) : Chord 11) ((2,8) : Chord 11) ((1,9) : Chord 11) ((2,8) : Chord 11) ((1,8) : Chord 11)
  · rfl
  · rw [←value_eq _ (by change 2+1<8;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 2+1<8;decide) (by change 1+1<9;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 2+1<8;decide) (by change 1+1<8;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N11
