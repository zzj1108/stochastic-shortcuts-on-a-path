import Appendix.RC51B00
import Appendix.RC51B01
import Appendix.RC51B02
import Appendix.RC51B03
import Appendix.RC51B04
import Appendix.RC51B05
import Appendix.RC51B06
import Appendix.RC51B07
import Appendix.RC51B08
import Appendix.RC51B09
import Appendix.RC51B10
import Appendix.RC51B11
import Appendix.RC51B12
import Appendix.RC51B13
import Appendix.RC51B14
import Appendix.RC51B15
import Appendix.RC51B16
import Appendix.RC51B17
import Appendix.RC51B18
import Appendix.RC51B19
import Appendix.RC51B20
import Appendix.RC51B21
import Appendix.RC51B22
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,Bool.and_self]
private theorem path_total : total (@pathDist 51)=22100 := by
  change total (fun x y : Fin 51=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 51 (10,40) (9,40) (9,40) (11,41) 17260 8890 17231 9165 29 304 := by
  apply certify_crossing sample 17231 9165 29 304 (by decide)
    ((10,40) : Chord 51) ((10,40) : Chord 51) ((9,40) : Chord 51) ((9,40) : Chord 51) ((11,41) : Chord 51)
  · rfl
  · rw [←value_eq _ (by change 10+1<40;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 10+1<40;decide) (by change 9+1<40;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 9+1<40;decide) (by change 11+1<41;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N51
