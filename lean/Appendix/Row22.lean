import Appendix.RC22B00
import Appendix.RC22B01
import Appendix.RC22B02
import Appendix.RC22B03
import Appendix.RC22B04
import Appendix.RC22B05
import Appendix.RC22B06
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,Bool.and_self]
private theorem path_total : total (@pathDist 22)=1771 := by
  change total (fun x y : Fin 22=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 22 (4,17) (3,17) (3,17) (4,18) 1279 684 1278 691 1 8 := by
  apply certify_crossing sample 1278 691 1 8 (by decide)
    ((4,17) : Chord 22) ((4,17) : Chord 22) ((3,17) : Chord 22) ((3,17) : Chord 22) ((4,18) : Chord 22)
  · rfl
  · rw [←value_eq _ (by change 4+1<17;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 4+1<17;decide) (by change 3+1<17;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 3+1<17;decide) (by change 4+1<18;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N22
