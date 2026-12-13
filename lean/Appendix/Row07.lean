import Appendix.RC07B00
import Appendix.RC07B01
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N7
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,Bool.and_self]
private theorem path_total : total (@pathDist 7)=56 := by
  change total (fun x y : Fin 7=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 7 (1,5) (0,5) (0,5) (2,6) 30 19 27 20 3 4 := by
  apply certify_crossing sample 27 20 3 4 (by decide)
    ((1,5) : Chord 7) ((1,5) : Chord 7) ((0,5) : Chord 7) ((0,5) : Chord 7) ((2,6) : Chord 7)
  · rfl
  · rw [←value_eq _ (by change 1+1<5;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 1+1<5;decide) (by change 0+1<5;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 0+1<5;decide) (by change 2+1<6;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N7
