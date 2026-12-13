import Appendix.RC26B00
import Appendix.RC26B01
import Appendix.RC26B02
import Appendix.RC26B03
import Appendix.RC26B04
import Appendix.RC26B05
import Appendix.RC26B06
import Appendix.RC26B07
import Appendix.RC26B08
import Appendix.RC26B09
import Appendix.RC26B10
import Appendix.RC26B11
import Appendix.RC26B12
import Appendix.RC26B13
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private theorem checked : ∀ e∈sample.active,sample.check e sample.active=true := by
  rw [listing];apply List.all_eq_true.mp
  change (group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13).all (fun z=>sample.check z entries)=true
  simp only [List.all_append,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,Bool.and_self]
private theorem path_total : total (@pathDist 26)=2925 := by
  change total (fun x y : Fin 26=>Cert.path x.val y.val)=_;rw [total_raw];decide +kernel
theorem result : CrossingRow 26 (4,20) (5,21) (4,20) (6,20) 2160 1155 2149 1194 11 50 := by
  apply certify_crossing sample 2149 1194 11 50 (by decide)
    ((4,20) : Chord 26) ((4,20) : Chord 26) ((5,21) : Chord 26) ((4,20) : Chord 26) ((6,20) : Chord 26)
  · rfl
  · rw [←value_eq _ (by change 4+1<20;decide)];decide +kernel
  · exact path_total
  · decide +kernel
  · exact checked
  · decide
  · decide
  · apply witnessed_profile _ _ (by change 4+1<20;decide) (by change 5+1<21;decide) (by decide) path_total <;> decide +kernel
  · apply witnessed_profile _ _ (by change 4+1<20;decide) (by change 6+1<20;decide) (by decide) path_total <;> decide +kernel
  all_goals decide
#print axioms result
end Shortcuts.Appendix.N26
