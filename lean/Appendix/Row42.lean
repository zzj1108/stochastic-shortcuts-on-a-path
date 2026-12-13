import Appendix.RC42B00
import Appendix.RC42B01
import Appendix.RC42B02
import Appendix.RC42B03
import Appendix.RC42B04
import Appendix.RC42B05
import Appendix.RC42B06
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,Bool.and_self]
private theorem path_total : total (@pathDist 42)=12341 := by
  change total (fun x y : Fin 42=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 42 (8,33) (8,32) (7,33) (9,33) 9514 4934 9508 5082 3 77 := by
  apply certify_crossing sample 9508 5082 3 77 (by decide)
    ((8,33) : Chord 42) ((8,33) : Chord 42) ((8,32) : Chord 42) ((7,33) : Chord 42) ((9,33) : Chord 42)
  · rfl
  · rw [←value_eq _ (by change 8+1<33;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 8+1<33;decide) (by change 8+1<32;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 7+1<33;decide) (by change 9+1<33;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N42
