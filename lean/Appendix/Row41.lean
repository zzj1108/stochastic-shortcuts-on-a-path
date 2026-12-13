import Appendix.RC41B00
import Appendix.RC41B01
import Appendix.RC41B02
import Appendix.RC41B03
import Appendix.RC41B04
import Appendix.RC41B05
import Appendix.RC41B06
import Appendix.RC41B07
import Appendix.RC41B08
import Appendix.RC41B09
import Appendix.RC41B10
import Appendix.RC41B11
import Appendix.RC41B12
import Appendix.RC41B13
import Appendix.RC41B14
import Appendix.RC41B15
import Appendix.RC41B16
import Appendix.RC41B17
import Appendix.RC41B18
import Appendix.RC41B19
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,Bool.and_self]
private theorem path_total : total (@pathDist 41)=11480 := by
  change total (fun x y : Fin 41=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 41 (8,32) (7,32) (7,32) (9,33) 8838 4586 8815 4758 23 195 := by
  apply certify_crossing sample 8815 4758 23 195 (by decide)
    ((8,32) : Chord 41) ((8,32) : Chord 41) ((7,32) : Chord 41) ((7,32) : Chord 41) ((9,33) : Chord 41)
  · rfl
  · rw [←value_eq _ (by change 8+1<32;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 8+1<32;decide) (by change 7+1<32;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 7+1<32;decide) (by change 9+1<33;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N41
