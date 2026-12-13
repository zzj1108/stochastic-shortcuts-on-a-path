import Appendix.RC53B00
import Appendix.RC53B01
import Appendix.RC53B02
import Appendix.RC53B03
import Appendix.RC53B04
import Appendix.RC53B05
import Appendix.RC53B06
import Appendix.RC53B07
import Appendix.RC53B08
import Appendix.RC53B09
import Appendix.RC53B10
import Appendix.RC53B11
import Appendix.RC53B12
import Appendix.RC53B13
import Appendix.RC53B14
import Appendix.RC53B15
import Appendix.RC53B16
import Appendix.RC53B17
import Appendix.RC53B18
import Appendix.RC53B19
import Appendix.RC53B20
import Appendix.RC53B21
import Appendix.RC53B22
import Appendix.RC53B23
import Appendix.RC53B24
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,Bool.and_self]
private theorem path_total : total (@pathDist 53)=24804 := by
  change total (fun x y : Fin 53=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 53 (10,42) (10,41) (10,41) (11,43) 19416 9986 19385 10285 31 330 := by
  apply certify_crossing sample 19385 10285 31 330 (by decide)
    ((10,42) : Chord 53) ((10,42) : Chord 53) ((10,41) : Chord 53) ((10,41) : Chord 53) ((11,43) : Chord 53)
  · rfl
  · rw [←value_eq _ (by change 10+1<42;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 10+1<42;decide) (by change 10+1<41;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 10+1<41;decide) (by change 11+1<43;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N53
