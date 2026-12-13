import Appendix.RC58B00
import Appendix.RC58B01
import Appendix.RC58B02
import Appendix.RC58B03
import Appendix.RC58B04
import Appendix.RC58B05
import Appendix.RC58B06
import Appendix.RC58B07
import Appendix.RC58B08
import Appendix.RC58B09
import Appendix.RC58B10
import Appendix.RC58B11
import Appendix.RC58B12
import Appendix.RC58B13
import Appendix.RC58B14
import Appendix.RC58B15
import Appendix.RC58B16
import Appendix.RC58B17
import Appendix.RC58B18
import Appendix.RC58B19
import Appendix.RC58B20
import Appendix.RC58B21
import Appendix.RC58B22
import Appendix.RC58B23
import Appendix.RC58B24
import Appendix.RC58B25
import Appendix.RC58B26
import Appendix.RC58B27
import Appendix.RC58B28
import Appendix.RC58B29
import Appendix.RC58B30
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26 ++ group27 ++ group28 ++ group29 ++ group30).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,Bool.and_self]
private theorem path_total : total (@pathDist 58)=32509 := by
  change total (fun x y : Fin 58=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 58 (11,45) (12,46) (11,45) (11,47) 25576 13184 25551 13415 25 256 := by
  apply certify_crossing sample 25551 13415 25 256 (by decide)
    ((11,45) : Chord 58) ((11,45) : Chord 58) ((12,46) : Chord 58) ((11,45) : Chord 58) ((11,47) : Chord 58)
  · rfl
  · rw [←value_eq _ (by change 11+1<45;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 11+1<45;decide) (by change 12+1<46;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 11+1<45;decide) (by change 11+1<47;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N58
