import Appendix.RC57B00
import Appendix.RC57B01
import Appendix.RC57B02
import Appendix.RC57B03
import Appendix.RC57B04
import Appendix.RC57B05
import Appendix.RC57B06
import Appendix.RC57B07
import Appendix.RC57B08
import Appendix.RC57B09
import Appendix.RC57B10
import Appendix.RC57B11
import Appendix.RC57B12
import Appendix.RC57B13
import Appendix.RC57B14
import Appendix.RC57B15
import Appendix.RC57B16
import Appendix.RC57B17
import Appendix.RC57B18
import Appendix.RC57B19
import Appendix.RC57B20
import Appendix.RC57B21
import Appendix.RC57B22
import Appendix.RC57B23
import Appendix.RC57B24
import Appendix.RC57B25
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,Bool.and_self]
private theorem path_total : total (@pathDist 57)=30856 := by
  change total (fun x y : Fin 57=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 57 (11,45) (11,44) (11,44) (12,46) 24248 12448 24215 12799 11 128 := by
  apply certify_crossing sample 24215 12799 11 128 (by decide)
    ((11,45) : Chord 57) ((11,45) : Chord 57) ((11,44) : Chord 57) ((11,44) : Chord 57) ((12,46) : Chord 57)
  · rfl
  · rw [←value_eq _ (by change 11+1<45;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 11+1<45;decide) (by change 11+1<44;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 11+1<44;decide) (by change 12+1<46;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N57
