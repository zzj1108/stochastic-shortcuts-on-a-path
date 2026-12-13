import Appendix.RC28B00
import Appendix.RC28B01
import Appendix.RC28B02
import Appendix.RC28B03
import Appendix.RC28B04
import Appendix.RC28B05
import Appendix.RC28B06
import Appendix.RC28B07
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,Bool.and_self]
private theorem path_total : total (@pathDist 28)=3654 := by
  change total (fun x y : Fin 28=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 28 (5,22) (5,21) (5,21) (5,23) 2718 1436 2712 1493 2 21 := by
  apply certify_crossing sample 2712 1493 2 21 (by decide)
    ((5,22) : Chord 28) ((5,22) : Chord 28) ((5,21) : Chord 28) ((5,21) : Chord 28) ((5,23) : Chord 28)
  · rfl
  · rw [←value_eq _ (by change 5+1<22;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 5+1<22;decide) (by change 5+1<21;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 5+1<21;decide) (by change 5+1<23;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N28
