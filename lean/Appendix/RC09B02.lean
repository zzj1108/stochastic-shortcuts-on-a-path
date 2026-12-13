import Appendix.RC09Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N9
open Cert
private def cols2_0 : List Nat := columnHints% 9 4 8
private theorem check2_0 : sample.check ((4,8),21) entries=true := by
  apply check_from_cache sample ((4,8),21) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 9 5 7
private theorem check2_1 : sample.check ((5,7),12) entries=true := by
  apply check_from_cache sample ((5,7),12) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 9 5 8
private theorem check2_2 : sample.check ((5,8),12) entries=true := by
  apply check_from_cache sample ((5,8),12) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_3 : sample.check ((6,8),7) entries=true := by decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,8),21) entries && (sample.check ((5,7),12) entries && (sample.check ((5,8),12) entries && (sample.check ((6,8),7) entries && (true)))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,Bool.true_and]
end Shortcuts.Appendix.N9
