import Appendix.RC52B00
import Appendix.RC52B01
import Appendix.RC52B02
import Appendix.RC52B03
import Appendix.RC52B04
import Appendix.RC52B05
import Appendix.RC52B06
import Appendix.RC52B07
import Appendix.RC52B08
import Appendix.RC52B09
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,Bool.and_self]
private theorem path_total : total (@pathDist 52)=23426 := by
  change total (fun x y : Fin 52=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 52 (10,41) (10,40) (10,40) (10,42) 18315 9430 18305 9665 2 49 := by
  apply certify_crossing sample 18305 9665 2 49 (by decide)
    ((10,41) : Chord 52) ((10,41) : Chord 52) ((10,40) : Chord 52) ((10,40) : Chord 52) ((10,42) : Chord 52)
  · rfl
  · rw [←value_eq _ (by change 10+1<41;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 10+1<41;decide) (by change 10+1<40;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 10+1<40;decide) (by change 10+1<42;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N52
