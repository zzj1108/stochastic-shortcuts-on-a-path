import Appendix.RC16Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private def cols2_0 : List Nat := columnHints% 16 1 13
private theorem check2_0 : sample.check ((1,13),221) entries=true := by
  apply check_from_cache sample ((1,13),221) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 16 1 14
private theorem check2_1 : sample.check ((1,14),208) entries=true := by
  apply check_from_cache sample ((1,14),208) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 16 1 15
private theorem check2_2 : sample.check ((1,15),189) entries=true := by
  apply check_from_cache sample ((1,15),189) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 16 2 4
private theorem check2_3 : sample.check ((2,4),36) entries=true := by
  apply check_from_cache sample ((2,4),36) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 16 2 5
private theorem check2_4 : sample.check ((2,5),66) entries=true := by
  apply check_from_cache sample ((2,5),66) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 16 2 6
private theorem check2_5 : sample.check ((2,6),103) entries=true := by
  apply check_from_cache sample ((2,6),103) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 16 2 7
private theorem check2_6 : sample.check ((2,7),132) entries=true := by
  apply check_from_cache sample ((2,7),132) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 16 2 8
private theorem check2_7 : sample.check ((2,8),165) entries=true := by
  apply check_from_cache sample ((2,8),165) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 16 2 9
private theorem check2_8 : sample.check ((2,9),188) entries=true := by
  apply check_from_cache sample ((2,9),188) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 16 2 10
private theorem check2_9 : sample.check ((2,10),212) entries=true := by
  apply check_from_cache sample ((2,10),212) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 16 2 11
private theorem check2_10 : sample.check ((2,11),224) entries=true := by
  apply check_from_cache sample ((2,11),224) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 16 2 12
private theorem check2_11 : sample.check ((2,12),234) entries=true := by
  apply check_from_cache sample ((2,12),234) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,13),221) entries && (sample.check ((1,14),208) entries && (sample.check ((1,15),189) entries && (sample.check ((2,4),36) entries && (sample.check ((2,5),66) entries && (sample.check ((2,6),103) entries && (sample.check ((2,7),132) entries && (sample.check ((2,8),165) entries && (sample.check ((2,9),188) entries && (sample.check ((2,10),212) entries && (sample.check ((2,11),224) entries && (sample.check ((2,12),234) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N16
