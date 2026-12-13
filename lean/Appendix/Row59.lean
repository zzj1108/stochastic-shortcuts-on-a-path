import Appendix.RC59B00
import Appendix.RC59B01
import Appendix.RC59B02
import Appendix.RC59B03
import Appendix.RC59B04
import Appendix.RC59B05
import Appendix.RC59B06
import Appendix.RC59B07
import Appendix.RC59B08
import Appendix.RC59B09
import Appendix.RC59B10
import Appendix.RC59B11
import Appendix.RC59B12
import Appendix.RC59B13
import Appendix.RC59B14
import Appendix.RC59B15
import Appendix.RC59B16
import Appendix.RC59B17
import Appendix.RC59B18
import Appendix.RC59B19
import Appendix.RC59B20
import Appendix.RC59B21
import Appendix.RC59B22
import Appendix.RC59B23
import Appendix.RC59B24
import Appendix.RC59B25
import Appendix.RC59B26
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,Bool.and_self]
private theorem path_total : total (@pathDist 59)=34220 := by
  change total (fun x y : Fin 59=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 59 (12,46) (11,47) (11,47) (11,45) 26945 13761 26912 14124 1 12 := by
  apply certify_crossing sample 26912 14124 1 12 (by decide)
    ((12,46) : Chord 59) ((12,46) : Chord 59) ((11,47) : Chord 59) ((11,47) : Chord 59) ((11,45) : Chord 59)
  · rfl
  · rw [←value_eq _ (by change 12+1<46;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 12+1<46;decide) (by change 11+1<47;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 11+1<47;decide) (by change 11+1<45;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N59
