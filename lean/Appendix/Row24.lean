import Appendix.RC24B00
import Appendix.RC24B01
import Appendix.RC24B02
import Appendix.RC24B03
import Appendix.RC24B04
import Appendix.RC24B05
import Appendix.RC24B06
import Appendix.RC24B07
import Appendix.RC24B08
import Appendix.RC24B09
import Appendix.RC24B10
import Appendix.RC24B11
import Appendix.RC24B12
import Appendix.RC24B13
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,Bool.and_self]
private theorem path_total : total (@pathDist 24)=2300 := by
  change total (fun x y : Fin 24=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 24 (4,18) (5,19) (4,18) (4,20) 1682 906 1673 933 1 4 := by
  apply certify_crossing sample 1673 933 1 4 (by decide)
    ((4,18) : Chord 24) ((4,18) : Chord 24) ((5,19) : Chord 24) ((4,18) : Chord 24) ((4,20) : Chord 24)
  · rfl
  · rw [←value_eq _ (by change 4+1<18;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 4+1<18;decide) (by change 5+1<19;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 4+1<18;decide) (by change 4+1<20;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N24
