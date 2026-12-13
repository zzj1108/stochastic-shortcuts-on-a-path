import Appendix.RC54B00
import Appendix.RC54B01
import Appendix.RC54B02
import Appendix.RC54B03
import Appendix.RC54B04
import Appendix.RC54B05
import Appendix.RC54B06
import Appendix.RC54B07
import Appendix.RC54B08
import Appendix.RC54B09
import Appendix.RC54B10
import Appendix.RC54B11
import Appendix.RC54B12
import Appendix.RC54B13
import Appendix.RC54B14
import Appendix.RC54B15
import Appendix.RC54B16
import Appendix.RC54B17
import Appendix.RC54B18
import Appendix.RC54B19
import Appendix.RC54B20
import Appendix.RC54B21
import Appendix.RC54B22
import Appendix.RC54B23
import Appendix.RC54B24
import Appendix.RC54B25
import Appendix.RC54B26
import Appendix.RC54B27
import Appendix.RC54B28
import Appendix.RC54B29
import Appendix.RC54B30
import Appendix.RC54B31
import Appendix.RC54B32
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26 ++ group27 ++ group28 ++ group29 ++ group30 ++ group31 ++ group32).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,Bool.and_self]
private theorem path_total : total (@pathDist 54)=26235 := by
  change total (fun x y : Fin 54=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 54 (10,42) (11,43) (9,43) (12,43) 20564 10623 20486 11206 78 661 := by
  apply certify_crossing sample 20486 11206 78 661 (by decide)
    ((10,42) : Chord 54) ((10,42) : Chord 54) ((11,43) : Chord 54) ((9,43) : Chord 54) ((12,43) : Chord 54)
  · rfl
  · rw [←value_eq _ (by change 10+1<42;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 10+1<42;decide) (by change 11+1<43;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 9+1<43;decide) (by change 12+1<43;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N54
