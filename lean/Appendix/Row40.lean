import Appendix.RC40B00
import Appendix.RC40B01
import Appendix.RC40B02
import Appendix.RC40B03
import Appendix.RC40B04
import Appendix.RC40B05
import Appendix.RC40B06
import Appendix.RC40B07
import Appendix.RC40B08
import Appendix.RC40B09
import Appendix.RC40B10
import Appendix.RC40B11
import Appendix.RC40B12
import Appendix.RC40B13
import Appendix.RC40B14
import Appendix.RC40B15
import Appendix.RC40B16
import Appendix.RC40B17
import Appendix.RC40B18
import Appendix.RC40B19
import Appendix.RC40B20
import Appendix.RC40B21
import Appendix.RC40B22
import Appendix.RC40B23
import Appendix.RC40B24
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,Bool.and_self]
private theorem path_total : total (@pathDist 40)=10660 := by
  change total (fun x y : Fin 40=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 40 (7,31) (8,32) (8,30) (8,33) 8196 4282 8139 4584 57 359 := by
  apply certify_crossing sample 8139 4584 57 359 (by decide)
    ((7,31) : Chord 40) ((7,31) : Chord 40) ((8,32) : Chord 40) ((8,30) : Chord 40) ((8,33) : Chord 40)
  · rfl
  · rw [←value_eq _ (by change 7+1<31;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 7+1<31;decide) (by change 8+1<32;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 8+1<30;decide) (by change 8+1<33;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N40
