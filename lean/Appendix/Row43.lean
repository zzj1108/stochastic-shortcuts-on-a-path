import Appendix.RC43B00
import Appendix.RC43B01
import Appendix.RC43B02
import Appendix.RC43B03
import Appendix.RC43B04
import Appendix.RC43B05
import Appendix.RC43B06
import Appendix.RC43B07
import Appendix.RC43B08
import Appendix.RC43B09
import Appendix.RC43B10
import Appendix.RC43B11
import Appendix.RC43B12
import Appendix.RC43B13
import Appendix.RC43B14
import Appendix.RC43B15
import Appendix.RC43B16
import Appendix.RC43B17
import Appendix.RC43B18
import Appendix.RC43B19
import Appendix.RC43B20
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,Bool.and_self]
private theorem path_total : total (@pathDist 43)=13244 := by
  change total (fun x y : Fin 43=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 43 (8,34) (8,33) (8,33) (9,35) 10231 5297 10206 5488 25 216 := by
  apply certify_crossing sample 10206 5488 25 216 (by decide)
    ((8,34) : Chord 43) ((8,34) : Chord 43) ((8,33) : Chord 43) ((8,33) : Chord 43) ((9,35) : Chord 43)
  · rfl
  · rw [←value_eq _ (by change 8+1<34;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 8+1<34;decide) (by change 8+1<33;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 8+1<33;decide) (by change 9+1<35;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N43
