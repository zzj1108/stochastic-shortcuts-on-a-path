import Appendix.RC27B00
import Appendix.RC27B01
import Appendix.RC27B02
import Appendix.RC27B03
import Appendix.RC27B04
import Appendix.RC27B05
import Appendix.RC27B06
import Appendix.RC27B07
import Appendix.RC27B08
import Appendix.RC27B09
import Appendix.RC27B10
import Appendix.RC27B11
import Appendix.RC27B12
import Appendix.RC27B13
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,Bool.and_self]
private theorem path_total : total (@pathDist 27)=3276 := by
  change total (fun x y : Fin 27=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 27 (5,21) (4,21) (4,21) (6,22) 2427 1284 2412 1351 15 82 := by
  apply certify_crossing sample 2412 1351 15 82 (by decide)
    ((5,21) : Chord 27) ((5,21) : Chord 27) ((4,21) : Chord 27) ((4,21) : Chord 27) ((6,22) : Chord 27)
  · rfl
  · rw [←value_eq _ (by change 5+1<21;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 5+1<21;decide) (by change 4+1<21;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 4+1<21;decide) (by change 6+1<22;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N27
