import Appendix.RC15B00
import Appendix.RC15B01
import Appendix.RC15B02
import Appendix.RC15B03
import Appendix.RC15B04
import Appendix.RC15B05
import Appendix.RC15B06
import Appendix.RC15B07
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,Bool.and_self]
private theorem path_total : total (@pathDist 15)=560 := by
  change total (fun x y : Fin 15=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 15 (2,12) (3,11) (2,12) (2,11) 380 207 379 209 1 3 := by
  apply certify_crossing sample 379 209 1 3 (by decide)
    ((2,12) : Chord 15) ((2,12) : Chord 15) ((3,11) : Chord 15) ((2,12) : Chord 15) ((2,11) : Chord 15)
  · rfl
  · rw [←value_eq _ (by change 2+1<12;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 2+1<12;decide) (by change 3+1<11;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 2+1<12;decide) (by change 2+1<11;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N15
