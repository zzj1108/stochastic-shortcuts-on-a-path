import Appendix.RC31B00
import Appendix.RC31B01
import Appendix.RC31B02
import Appendix.RC31B03
import Appendix.RC31B04
import Appendix.RC31B05
import Appendix.RC31B06
import Appendix.RC31B07
import Appendix.RC31B08
import Appendix.RC31B09
import Appendix.RC31B10
import Appendix.RC31B11
import Appendix.RC31B12
import Appendix.RC31B13
import Appendix.RC31B14
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,Bool.and_self]
private theorem path_total : total (@pathDist 31)=4960 := by
  change total (fun x y : Fin 31=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 31 (6,24) (5,24) (5,24) (7,25) 3729 1959 3712 2052 17 110 := by
  apply certify_crossing sample 3712 2052 17 110 (by decide)
    ((6,24) : Chord 31) ((6,24) : Chord 31) ((5,24) : Chord 31) ((5,24) : Chord 31) ((7,25) : Chord 31)
  · rfl
  · rw [←value_eq _ (by change 6+1<24;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 6+1<24;decide) (by change 5+1<24;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 5+1<24;decide) (by change 7+1<25;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N31
