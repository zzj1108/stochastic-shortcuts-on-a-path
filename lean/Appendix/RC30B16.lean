import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols16_0 : List Nat := columnHints% 30 12 26
private theorem check16_0 : sample.check ((12,26),1343) entries=true := by
  apply check_from_cache sample ((12,26),1343) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_1 : sample.check ((12,27),1288) entries=true := by decide +kernel
private theorem check16_2 : sample.check ((12,28),1216) entries=true := by decide +kernel
private theorem check16_3 : sample.check ((12,29),1104) entries=true := by decide +kernel
private theorem check16_4 : sample.check ((13,20),986) entries=true := by decide +kernel
private theorem check16_5 : sample.check ((13,21),1094) entries=true := by decide +kernel
private theorem check16_6 : sample.check ((13,22),1168) entries=true := by decide +kernel
private theorem check16_7 : sample.check ((13,23),1232) entries=true := by decide +kernel
private theorem check16_8 : sample.check ((13,24),1260) entries=true := by decide +kernel
private theorem check16_9 : sample.check ((13,25),1275) entries=true := by decide +kernel
private theorem check16_10 : sample.check ((13,26),1252) entries=true := by decide +kernel
private theorem check16_11 : sample.check ((13,27),1213) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,26),1343) entries && (sample.check ((12,27),1288) entries && (sample.check ((12,28),1216) entries && (sample.check ((12,29),1104) entries && (sample.check ((13,20),986) entries && (sample.check ((13,21),1094) entries && (sample.check ((13,22),1168) entries && (sample.check ((13,23),1232) entries && (sample.check ((13,24),1260) entries && (sample.check ((13,25),1275) entries && (sample.check ((13,26),1252) entries && (sample.check ((13,27),1213) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N30
