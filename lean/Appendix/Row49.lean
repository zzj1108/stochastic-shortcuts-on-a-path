import Appendix.RC49B00
import Appendix.RC49B01
import Appendix.RC49B02
import Appendix.RC49B03
import Appendix.RC49B04
import Appendix.RC49B05
import Appendix.RC49B06
import Appendix.RC49B07
import Appendix.RC49B08
import Appendix.RC49B09
import Appendix.RC49B10
import Appendix.RC49B11
import Appendix.RC49B12
import Appendix.RC49B13
import Appendix.RC49B14
import Appendix.RC49B15
import Appendix.RC49B16
import Appendix.RC49B17
import Appendix.RC49B18
import Appendix.RC49B19
import Appendix.RC49B20
import Appendix.RC49B21
import Appendix.RC49B22
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,Bool.and_self]
private theorem path_total : total (@pathDist 49)=19600 := by
  change total (fun x y : Fin 49=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 49 (9,39) (10,38) (9,39) (9,37) 15274 7835 15247 8078 1 10 := by
  apply certify_crossing sample 15247 8078 1 10 (by decide)
    ((9,39) : Chord 49) ((9,39) : Chord 49) ((10,38) : Chord 49) ((9,39) : Chord 49) ((9,37) : Chord 49)
  · rfl
  · rw [←value_eq _ (by change 9+1<39;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 9+1<39;decide) (by change 10+1<38;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 9+1<39;decide) (by change 9+1<37;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N49
