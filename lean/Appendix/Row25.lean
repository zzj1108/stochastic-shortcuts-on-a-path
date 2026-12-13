import Appendix.RC25B00
import Appendix.RC25B01
import Appendix.RC25B02
import Appendix.RC25B03
import Appendix.RC25B04
import Appendix.RC25B05
import Appendix.RC25B06
import Appendix.RC25B07
import Appendix.RC25B08
import Appendix.RC25B09
import Appendix.RC25B10
import Appendix.RC25B11
import Appendix.RC25B12
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,Bool.and_self]
private theorem path_total : total (@pathDist 25)=2600 := by
  change total (fun x y : Fin 25=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 25 (4,20) (5,19) (4,20) (4,18) 1911 1005 1898 1057 1 5 := by
  apply certify_crossing sample 1898 1057 1 5 (by decide)
    ((4,20) : Chord 25) ((4,20) : Chord 25) ((5,19) : Chord 25) ((4,20) : Chord 25) ((4,18) : Chord 25)
  · rfl
  · rw [←value_eq _ (by change 4+1<20;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 4+1<20;decide) (by change 5+1<19;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 4+1<20;decide) (by change 4+1<18;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N25
