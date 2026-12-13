import Appendix.RC23B00
import Appendix.RC23B01
import Appendix.RC23B02
import Appendix.RC23B03
import Appendix.RC23B04
import Appendix.RC23B05
import Appendix.RC23B06
import Appendix.RC23B07
import Appendix.RC23B08
import Appendix.RC23B09
import Appendix.RC23B10
import Appendix.RC23B11
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,Bool.and_self]
private theorem path_total : total (@pathDist 23)=2024 := by
  change total (fun x y : Fin 23=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 23 (4,18) (4,17) (4,17) (5,19) 1470 785 1457 832 13 60 := by
  apply certify_crossing sample 1457 832 13 60 (by decide)
    ((4,18) : Chord 23) ((4,18) : Chord 23) ((4,17) : Chord 23) ((4,17) : Chord 23) ((5,19) : Chord 23)
  · rfl
  · rw [←value_eq _ (by change 4+1<18;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 4+1<18;decide) (by change 4+1<17;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 4+1<17;decide) (by change 5+1<19;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N23
