import Appendix.RC34B00
import Appendix.RC34B01
import Appendix.RC34B02
import Appendix.RC34B03
import Appendix.RC34B04
import Appendix.RC34B05
import Appendix.RC34B06
import Appendix.RC34B07
import Appendix.RC34B08
import Appendix.RC34B09
import Appendix.RC34B10
import Appendix.RC34B11
import Appendix.RC34B12
import Appendix.RC34B13
import Appendix.RC34B14
import Appendix.RC34B15
import Appendix.RC34B16
import Appendix.RC34B17
import Appendix.RC34B18
import Appendix.RC34B19
import Appendix.RC34B20
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,Bool.and_self]
private theorem path_total : total (@pathDist 34)=6545 := by
  change total (fun x y : Fin 34=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 34 (6,26) (7,27) (5,27) (8,27) 4966 2616 4921 2818 45 247 := by
  apply certify_crossing sample 4921 2818 45 247 (by decide)
    ((6,26) : Chord 34) ((6,26) : Chord 34) ((7,27) : Chord 34) ((5,27) : Chord 34) ((8,27) : Chord 34)
  · rfl
  · rw [←value_eq _ (by change 6+1<26;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 6+1<26;decide) (by change 7+1<27;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 5+1<27;decide) (by change 8+1<27;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N34
