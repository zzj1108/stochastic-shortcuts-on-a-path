import Appendix.RC44B00
import Appendix.RC44B01
import Appendix.RC44B02
import Appendix.RC44B03
import Appendix.RC44B04
import Appendix.RC44B05
import Appendix.RC44B06
import Appendix.RC44B07
import Appendix.RC44B08
import Appendix.RC44B09
import Appendix.RC44B10
import Appendix.RC44B11
import Appendix.RC44B12
import Appendix.RC44B13
import Appendix.RC44B14
import Appendix.RC44B15
import Appendix.RC44B16
import Appendix.RC44B17
import Appendix.RC44B18
import Appendix.RC44B19
import Appendix.RC44B20
import Appendix.RC44B21
import Appendix.RC44B22
import Appendix.RC44B23
import Appendix.RC44B24
import Appendix.RC44B25
import Appendix.RC44B26
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,Bool.and_self]
private theorem path_total : total (@pathDist 44)=14190 := by
  change total (fun x y : Fin 44=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 44 (8,34) (9,35) (7,35) (10,35) 10984 5717 10923 6085 61 429 := by
  apply certify_crossing sample 10923 6085 61 429 (by decide)
    ((8,34) : Chord 44) ((8,34) : Chord 44) ((9,35) : Chord 44) ((7,35) : Chord 44) ((10,35) : Chord 44)
  · rfl
  · rw [←value_eq _ (by change 8+1<34;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 8+1<34;decide) (by change 9+1<35;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 7+1<35;decide) (by change 10+1<35;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N44
