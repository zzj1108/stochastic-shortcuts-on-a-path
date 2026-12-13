import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols21_0 : List Nat := columnHints% 40 14 33
private theorem check21_0 : sample.check ((14,33),3642) entries=true := by
  apply check_from_cache sample ((14,33),3642) cols21_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_1 : List Nat := columnHints% 40 14 34
private theorem check21_1 : sample.check ((14,34),3615) entries=true := by
  apply check_from_cache sample ((14,34),3615) cols21_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_2 : List Nat := columnHints% 40 14 35
private theorem check21_2 : sample.check ((14,35),3540) entries=true := by
  apply check_from_cache sample ((14,35),3540) cols21_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check21_3 : sample.check ((14,36),3445) entries=true := by decide +kernel
private theorem check21_4 : sample.check ((14,37),3300) entries=true := by decide +kernel
private theorem check21_5 : sample.check ((14,38),3132) entries=true := by decide +kernel
private theorem check21_6 : sample.check ((14,39),2912) entries=true := by decide +kernel
private theorem check21_7 : sample.check ((15,27),3043) entries=true := by decide +kernel
private theorem check21_8 : sample.check ((15,28),3184) entries=true := by decide +kernel
private theorem check21_9 : sample.check ((15,29),3315) entries=true := by decide +kernel
private theorem check21_10 : sample.check ((15,30),3402) entries=true := by decide +kernel
private theorem check21_11 : sample.check ((15,31),3476) entries=true := by decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,33),3642) entries && (sample.check ((14,34),3615) entries && (sample.check ((14,35),3540) entries && (sample.check ((14,36),3445) entries && (sample.check ((14,37),3300) entries && (sample.check ((14,38),3132) entries && (sample.check ((14,39),2912) entries && (sample.check ((15,27),3043) entries && (sample.check ((15,28),3184) entries && (sample.check ((15,29),3315) entries && (sample.check ((15,30),3402) entries && (sample.check ((15,31),3476) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N40
