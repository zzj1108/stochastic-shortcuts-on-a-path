import Appendix.RC36B00
import Appendix.RC36B01
import Appendix.RC36B02
import Appendix.RC36B03
import Appendix.RC36B04
import Appendix.RC36B05
import Appendix.RC36B06
import Appendix.RC36B07
import Appendix.RC36B08
import Appendix.RC36B09
import Appendix.RC36B10
import Appendix.RC36B11
import Appendix.RC36B12
import Appendix.RC36B13
import Appendix.RC36B14
import Appendix.RC36B15
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,Bool.and_self]
private theorem path_total : total (@pathDist 36)=7770 := by
  change total (fun x y : Fin 36=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 36 (6,28) (7,29) (6,28) (8,28) 5922 3108 5910 3194 6 49 := by
  apply certify_crossing sample 5910 3194 6 49 (by decide)
    ((6,28) : Chord 36) ((6,28) : Chord 36) ((7,29) : Chord 36) ((6,28) : Chord 36) ((8,28) : Chord 36)
  · rfl
  · rw [←value_eq _ (by change 6+1<28;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 6+1<28;decide) (by change 7+1<29;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 6+1<28;decide) (by change 8+1<28;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N36
