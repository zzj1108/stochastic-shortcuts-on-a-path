import Appendix.RC19B00
import Appendix.RC19B01
import Appendix.RC19B02
import Appendix.RC19B03
import Appendix.RC19B04
import Appendix.RC19B05
import Appendix.RC19B06
import Appendix.RC19B07
import Appendix.RC19B08
import Appendix.RC19B09
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,Bool.and_self]
private theorem path_total : total (@pathDist 19)=1140 := by
  change total (fun x y : Fin 19=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 19 (3,15) (3,14) (3,14) (4,16) 806 436 795 465 11 40 := by
  apply certify_crossing sample 795 465 11 40 (by decide)
    ((3,15) : Chord 19) ((3,15) : Chord 19) ((3,14) : Chord 19) ((3,14) : Chord 19) ((4,16) : Chord 19)
  · rfl
  · rw [←value_eq _ (by change 3+1<15;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 3+1<15;decide) (by change 3+1<14;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 3+1<14;decide) (by change 4+1<16;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N19
