import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols3_0 : List Nat := columnHints% 20 2 6
private theorem check3_0 : sample.check ((2,6),143) entries=true := by
  apply check_from_cache sample ((2,6),143) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 20 2 7
private theorem check3_1 : sample.check ((2,7),188) entries=true := by
  apply check_from_cache sample ((2,7),188) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 20 2 8
private theorem check3_2 : sample.check ((2,8),241) entries=true := by
  apply check_from_cache sample ((2,8),241) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 20 2 9
private theorem check3_3 : sample.check ((2,9),284) entries=true := by
  apply check_from_cache sample ((2,9),284) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 20 2 10
private theorem check3_4 : sample.check ((2,10),332) entries=true := by
  apply check_from_cache sample ((2,10),332) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 20 2 11
private theorem check3_5 : sample.check ((2,11),368) entries=true := by
  apply check_from_cache sample ((2,11),368) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 20 2 12
private theorem check3_6 : sample.check ((2,12),406) entries=true := by
  apply check_from_cache sample ((2,12),406) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 20 2 13
private theorem check3_7 : sample.check ((2,13),430) entries=true := by
  apply check_from_cache sample ((2,13),430) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 20 2 14
private theorem check3_8 : sample.check ((2,14),453) entries=true := by
  apply check_from_cache sample ((2,14),453) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 20 2 15
private theorem check3_9 : sample.check ((2,15),460) entries=true := by
  apply check_from_cache sample ((2,15),460) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 20 2 16
private theorem check3_10 : sample.check ((2,16),463) entries=true := by
  apply check_from_cache sample ((2,16),463) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 20 2 17
private theorem check3_11 : sample.check ((2,17),448) entries=true := by
  apply check_from_cache sample ((2,17),448) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,6),143) entries && (sample.check ((2,7),188) entries && (sample.check ((2,8),241) entries && (sample.check ((2,9),284) entries && (sample.check ((2,10),332) entries && (sample.check ((2,11),368) entries && (sample.check ((2,12),406) entries && (sample.check ((2,13),430) entries && (sample.check ((2,14),453) entries && (sample.check ((2,15),460) entries && (sample.check ((2,16),463) entries && (sample.check ((2,17),448) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N20
