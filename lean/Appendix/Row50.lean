import Appendix.RC50B00
import Appendix.RC50B01
import Appendix.RC50B02
import Appendix.RC50B03
import Appendix.RC50B04
import Appendix.RC50B05
import Appendix.RC50B06
import Appendix.RC50B07
import Appendix.RC50B08
import Appendix.RC50B09
import Appendix.RC50B10
import Appendix.RC50B11
import Appendix.RC50B12
import Appendix.RC50B13
import Appendix.RC50B14
import Appendix.RC50B15
import Appendix.RC50B16
import Appendix.RC50B17
import Appendix.RC50B18
import Appendix.RC50B19
import Appendix.RC50B20
import Appendix.RC50B21
import Appendix.RC50B22
import Appendix.RC50B23
import Appendix.RC50B24
import Appendix.RC50B25
import Appendix.RC50B26
import Appendix.RC50B27
import Appendix.RC50B28
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26 ++ group27 ++ group28).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,Bool.and_self]
private theorem path_total : total (@pathDist 50)=20825 := by
  change total (fun x y : Fin 50=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 50 (9,39) (10,40) (9,39) (11,39) 16250 8415 16226 8591 3 25 := by
  apply certify_crossing sample 16226 8591 3 25 (by decide)
    ((9,39) : Chord 50) ((9,39) : Chord 50) ((10,40) : Chord 50) ((9,39) : Chord 50) ((11,39) : Chord 50)
  · rfl
  · rw [←value_eq _ (by change 9+1<39;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 9+1<39;decide) (by change 10+1<40;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 9+1<39;decide) (by change 11+1<39;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N50
