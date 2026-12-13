import Appendix.RC16Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private def cols3_0 : List Nat := columnHints% 16 2 13
private theorem check3_0 : sample.check ((2,13),230) entries=true := by
  apply check_from_cache sample ((2,13),230) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 16 2 14
private theorem check3_1 : sample.check ((2,14),221) entries=true := by
  apply check_from_cache sample ((2,14),221) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 16 2 15
private theorem check3_2 : sample.check ((2,15),196) entries=true := by
  apply check_from_cache sample ((2,15),196) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 16 3 5
private theorem check3_3 : sample.check ((3,5),44) entries=true := by
  apply check_from_cache sample ((3,5),44) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 16 3 6
private theorem check3_4 : sample.check ((3,6),80) entries=true := by
  apply check_from_cache sample ((3,6),80) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 16 3 7
private theorem check3_5 : sample.check ((3,7),121) entries=true := by
  apply check_from_cache sample ((3,7),121) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 16 3 8
private theorem check3_6 : sample.check ((3,8),152) entries=true := by
  apply check_from_cache sample ((3,8),152) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 16 3 9
private theorem check3_7 : sample.check ((3,9),185) entries=true := by
  apply check_from_cache sample ((3,9),185) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 16 3 10
private theorem check3_8 : sample.check ((3,10),206) entries=true := by
  apply check_from_cache sample ((3,10),206) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 16 3 11
private theorem check3_9 : sample.check ((3,11),226) entries=true := by
  apply check_from_cache sample ((3,11),226) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 16 3 12
private theorem check3_10 : sample.check ((3,12),232) entries=true := by
  apply check_from_cache sample ((3,12),232) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 16 3 13
private theorem check3_11 : sample.check ((3,13),234) entries=true := by
  apply check_from_cache sample ((3,13),234) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,13),230) entries && (sample.check ((2,14),221) entries && (sample.check ((2,15),196) entries && (sample.check ((3,5),44) entries && (sample.check ((3,6),80) entries && (sample.check ((3,7),121) entries && (sample.check ((3,8),152) entries && (sample.check ((3,9),185) entries && (sample.check ((3,10),206) entries && (sample.check ((3,11),226) entries && (sample.check ((3,12),232) entries && (sample.check ((3,13),234) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N16
