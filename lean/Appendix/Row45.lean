import Appendix.RC45B00
import Appendix.RC45B01
import Appendix.RC45B02
import Appendix.RC45B03
import Appendix.RC45B04
import Appendix.RC45B05
import Appendix.RC45B06
import Appendix.RC45B07
import Appendix.RC45B08
import Appendix.RC45B09
import Appendix.RC45B10
import Appendix.RC45B11
import Appendix.RC45B12
import Appendix.RC45B13
import Appendix.RC45B14
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,Bool.and_self]
private theorem path_total : total (@pathDist 45)=15180 := by
  change total (fun x y : Fin 45=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 45 (9,35) (8,36) (9,35) (8,35) 11765 6048 11762 6084 1 13 := by
  apply certify_crossing sample 11762 6084 1 13 (by decide)
    ((9,35) : Chord 45) ((9,35) : Chord 45) ((8,36) : Chord 45) ((9,35) : Chord 45) ((8,35) : Chord 45)
  · rfl
  · rw [←value_eq _ (by change 9+1<35;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 9+1<35;decide) (by change 8+1<36;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 9+1<35;decide) (by change 8+1<35;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N45
