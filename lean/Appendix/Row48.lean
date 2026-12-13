import Appendix.RC48B00
import Appendix.RC48B01
import Appendix.RC48B02
import Appendix.RC48B03
import Appendix.RC48B04
import Appendix.RC48B05
import Appendix.RC48B06
import Appendix.RC48B07
import Appendix.RC48B08
import Appendix.RC48B09
import Appendix.RC48B10
import Appendix.RC48B11
import Appendix.RC48B12
import Appendix.RC48B13
import Appendix.RC48B14
import Appendix.RC48B15
import Appendix.RC48B16
import Appendix.RC48B17
import Appendix.RC48B18
import Appendix.RC48B19
import Appendix.RC48B20
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,Bool.and_self]
private theorem path_total : total (@pathDist 48)=18424 := by
  change total (fun x y : Fin 48=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 48 (9,37) (10,38) (9,37) (9,39) 14338 7439 14322 7592 16 169 := by
  apply certify_crossing sample 14322 7592 16 169 (by decide)
    ((9,37) : Chord 48) ((9,37) : Chord 48) ((10,38) : Chord 48) ((9,37) : Chord 48) ((9,39) : Chord 48)
  · rfl
  · rw [←value_eq _ (by change 9+1<37;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 9+1<37;decide) (by change 10+1<38;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 9+1<37;decide) (by change 9+1<39;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N48
