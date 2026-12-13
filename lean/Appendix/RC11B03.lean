import Appendix.RC11Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N11
open Cert
private def cols3_0 : List Nat := columnHints% 11 5 8
private theorem check3_0 : sample.check ((5,8),36) entries=true := by
  apply check_from_cache sample ((5,8),36) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 11 5 9
private theorem check3_1 : sample.check ((5,9),44) entries=true := by
  apply check_from_cache sample ((5,9),44) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_2 : sample.check ((5,10),38) entries=true := by decide +kernel
private theorem check3_3 : sample.check ((6,8),21) entries=true := by decide +kernel
private theorem check3_4 : sample.check ((6,9),28) entries=true := by decide +kernel
private theorem check3_5 : sample.check ((6,10),29) entries=true := by decide +kernel
private theorem check3_6 : sample.check ((7,9),16) entries=true := by decide +kernel
private theorem check3_7 : sample.check ((7,10),16) entries=true := by decide +kernel
private theorem check3_8 : sample.check ((8,10),9) entries=true := by decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,8),36) entries && (sample.check ((5,9),44) entries && (sample.check ((5,10),38) entries && (sample.check ((6,8),21) entries && (sample.check ((6,9),28) entries && (sample.check ((6,10),29) entries && (sample.check ((7,9),16) entries && (sample.check ((7,10),16) entries && (sample.check ((8,10),9) entries && (true))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,Bool.true_and]
end Shortcuts.Appendix.N11
