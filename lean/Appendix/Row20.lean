import Appendix.RC20B00
import Appendix.RC20B01
import Appendix.RC20B02
import Appendix.RC20B03
import Appendix.RC20B04
import Appendix.RC20B05
import Appendix.RC20B06
import Appendix.RC20B07
import Appendix.RC20B08
import Appendix.RC20B09
import Appendix.RC20B10
import Appendix.RC20B11
import Appendix.RC20B12
import Appendix.RC20B13
import Appendix.RC20B14
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,Bool.and_self]
private theorem path_total : total (@pathDist 20)=1330 := by
  change total (fun x y : Fin 20=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 20 (3,15) (4,16) (2,16) (5,16) 950 519 923 568 27 76 := by
  apply certify_crossing sample 923 568 27 76 (by decide)
    ((3,15) : Chord 20) ((3,15) : Chord 20) ((4,16) : Chord 20) ((2,16) : Chord 20) ((5,16) : Chord 20)
  · rfl
  · rw [←value_eq _ (by change 3+1<15;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 3+1<15;decide) (by change 4+1<16;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 2+1<16;decide) (by change 5+1<16;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N20
