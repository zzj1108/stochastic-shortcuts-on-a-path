import Appendix.RC37B00
import Appendix.RC37B01
import Appendix.RC37B02
import Appendix.RC37B03
import Appendix.RC37B04
import Appendix.RC37B05
import Appendix.RC37B06
import Appendix.RC37B07
import Appendix.RC37B08
import Appendix.RC37B09
import Appendix.RC37B10
import Appendix.RC37B11
import Appendix.RC37B12
import Appendix.RC37B13
import Appendix.RC37B14
import Appendix.RC37B15
import Appendix.RC37B16
import Appendix.RC37B17
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,Bool.and_self]
private theorem path_total : total (@pathDist 37)=8436 := by
  change total (fun x y : Fin 37=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 37 (7,29) (6,29) (6,28) (8,30) 6441 3355 6416 3521 25 191 := by
  apply certify_crossing sample 6416 3521 25 191 (by decide)
    ((7,29) : Chord 37) ((7,29) : Chord 37) ((6,29) : Chord 37) ((6,28) : Chord 37) ((8,30) : Chord 37)
  · rfl
  · rw [←value_eq _ (by change 7+1<29;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 7+1<29;decide) (by change 6+1<29;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 6+1<28;decide) (by change 8+1<30;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N37
