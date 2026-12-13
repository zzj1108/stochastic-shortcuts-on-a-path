import Appendix.RC10B00
import Appendix.RC10B01
import Appendix.RC10B02
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N10
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,Bool.and_self]
private theorem path_total : total (@pathDist 10)=165 := by
  change total (fun x y : Fin 10=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 10 (1,7) (2,8) (1,7) (3,8) 102 61 95 64 7 10 := by
  apply certify_crossing sample 95 64 7 10 (by decide)
    ((1,7) : Chord 10) ((1,7) : Chord 10) ((2,8) : Chord 10) ((1,7) : Chord 10) ((3,8) : Chord 10)
  · rfl
  · rw [←value_eq _ (by change 1+1<7;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 1+1<7;decide) (by change 2+1<8;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 1+1<7;decide) (by change 3+1<8;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N10
