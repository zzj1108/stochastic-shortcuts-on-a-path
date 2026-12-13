import Appendix.RC08B00
import Appendix.RC08B01
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N8
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,Bool.and_self]
private theorem path_total : total (@pathDist 8)=84 := by
  change total (fun x y : Fin 8=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 8 (1,6) (1,5) (0,6) (2,6) 47 29 46 30 1 2 := by
  apply certify_crossing sample 46 30 1 2 (by decide)
    ((1,6) : Chord 8) ((1,6) : Chord 8) ((1,5) : Chord 8) ((0,6) : Chord 8) ((2,6) : Chord 8)
  · rfl
  · rw [←value_eq _ (by change 1+1<6;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 1+1<6;decide) (by change 1+1<5;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 0+1<6;decide) (by change 2+1<6;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N8
