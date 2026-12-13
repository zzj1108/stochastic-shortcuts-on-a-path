import Appendix.RC60B00
import Appendix.RC60B01
import Appendix.RC60B02
import Appendix.RC60B03
import Appendix.RC60B04
import Appendix.RC60B05
import Appendix.RC60B06
import Appendix.RC60B07
import Appendix.RC60B08
import Appendix.RC60B09
import Appendix.RC60B10
import Appendix.RC60B11
import Appendix.RC60B12
import Appendix.RC60B13
import Appendix.RC60B14
import Appendix.RC60B15
import Appendix.RC60B16
import Appendix.RC60B17
import Appendix.RC60B18
import Appendix.RC60B19
import Appendix.RC60B20
import Appendix.RC60B21
import Appendix.RC60B22
import Appendix.RC60B23
import Appendix.RC60B24
import Appendix.RC60B25
import Appendix.RC60B26
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,Bool.and_self]
private theorem path_total : total (@pathDist 60)=35990 := by
  change total (fun x y : Fin 60=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 60 (11,47) (12,48) (11,47) (13,47) 28362 14601 28339 14866 23 288 := by
  apply certify_crossing sample 28339 14866 23 288 (by decide)
    ((11,47) : Chord 60) ((11,47) : Chord 60) ((12,48) : Chord 60) ((11,47) : Chord 60) ((13,47) : Chord 60)
  · rfl
  · rw [←value_eq _ (by change 11+1<47;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 11+1<47;decide) (by change 12+1<48;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 11+1<47;decide) (by change 13+1<47;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N60
