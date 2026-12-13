import Appendix.RC33B00
import Appendix.RC33B01
import Appendix.RC33B02
import Appendix.RC33B03
import Appendix.RC33B04
import Appendix.RC33B05
import Appendix.RC33B06
import Appendix.RC33B07
import Appendix.RC33B08
import Appendix.RC33B09
import Appendix.RC33B10
import Appendix.RC33B11
import Appendix.RC33B12
import Appendix.RC33B13
import Appendix.RC33B14
import Appendix.RC33B15
import Appendix.RC33B16
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,Bool.and_self]
private theorem path_total : total (@pathDist 33)=5984 := by
  change total (fun x y : Fin 33=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 33 (6,26) (6,25) (6,25) (7,27) 4525 2368 4506 2475 19 126 := by
  apply certify_crossing sample 4506 2475 19 126 (by decide)
    ((6,26) : Chord 33) ((6,26) : Chord 33) ((6,25) : Chord 33) ((6,25) : Chord 33) ((7,27) : Chord 33)
  · rfl
  · rw [←value_eq _ (by change 6+1<26;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 6+1<26;decide) (by change 6+1<25;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 6+1<25;decide) (by change 7+1<27;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N33
