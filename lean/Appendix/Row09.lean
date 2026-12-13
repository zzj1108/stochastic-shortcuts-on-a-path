import Appendix.RC09B00
import Appendix.RC09B01
import Appendix.RC09B02
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N9
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,Bool.and_self]
private theorem path_total : total (@pathDist 9)=120 := by
  change total (fun x y : Fin 9=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 9 (1,7) (1,6) (1,6) (2,8) 71 42 66 45 5 8 := by
  apply certify_crossing sample 66 45 5 8 (by decide)
    ((1,7) : Chord 9) ((1,7) : Chord 9) ((1,6) : Chord 9) ((1,6) : Chord 9) ((2,8) : Chord 9)
  · rfl
  · rw [←value_eq _ (by change 1+1<7;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 1+1<7;decide) (by change 1+1<6;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 1+1<6;decide) (by change 2+1<8;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N9
