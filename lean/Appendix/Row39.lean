import Appendix.RC39B00
import Appendix.RC39B01
import Appendix.RC39B02
import Appendix.RC39B03
import Appendix.RC39B04
import Appendix.RC39B05
import Appendix.RC39B06
import Appendix.RC39B07
import Appendix.RC39B08
import Appendix.RC39B09
import Appendix.RC39B10
import Appendix.RC39B11
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,Bool.and_self]
private theorem path_total : total (@pathDist 39)=9880 := by
  change total (fun x y : Fin 39=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 39 (7,31) (8,30) (7,31) (7,30) 7579 3914 7577 3936 1 12 := by
  apply certify_crossing sample 7577 3936 1 12 (by decide)
    ((7,31) : Chord 39) ((7,31) : Chord 39) ((8,30) : Chord 39) ((7,31) : Chord 39) ((7,30) : Chord 39)
  · rfl
  · rw [←value_eq _ (by change 7+1<31;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 7+1<31;decide) (by change 8+1<30;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 7+1<31;decide) (by change 7+1<30;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N39
