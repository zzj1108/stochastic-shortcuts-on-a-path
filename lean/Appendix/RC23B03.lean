import Appendix.RC23Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
private def cols3_0 : List Nat := columnHints% 23 2 21
private theorem check3_0 : sample.check ((2,21),636) entries=true := by
  apply check_from_cache sample ((2,21),636) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 23 2 22
private theorem check3_1 : sample.check ((2,22),585) entries=true := by
  apply check_from_cache sample ((2,22),585) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 23 3 10
private theorem check3_2 : sample.check ((3,10),416) entries=true := by
  apply check_from_cache sample ((3,10),416) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 23 3 11
private theorem check3_3 : sample.check ((3,11),485) entries=true := by
  apply check_from_cache sample ((3,11),485) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 23 3 12
private theorem check3_4 : sample.check ((3,12),540) entries=true := by
  apply check_from_cache sample ((3,12),540) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 23 3 13
private theorem check3_5 : sample.check ((3,13),598) entries=true := by
  apply check_from_cache sample ((3,13),598) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 23 3 14
private theorem check3_6 : sample.check ((3,14),640) entries=true := by
  apply check_from_cache sample ((3,14),640) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 23 3 15
private theorem check3_7 : sample.check ((3,15),682) entries=true := by
  apply check_from_cache sample ((3,15),682) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 23 3 16
private theorem check3_8 : sample.check ((3,16),706) entries=true := by
  apply check_from_cache sample ((3,16),706) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 23 3 17
private theorem check3_9 : sample.check ((3,17),727) entries=true := by
  apply check_from_cache sample ((3,17),727) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 23 3 18
private theorem check3_10 : sample.check ((3,18),728) entries=true := by
  apply check_from_cache sample ((3,18),728) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 23 3 19
private theorem check3_11 : sample.check ((3,19),723) entries=true := by
  apply check_from_cache sample ((3,19),723) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,21),636) entries && (sample.check ((2,22),585) entries && (sample.check ((3,10),416) entries && (sample.check ((3,11),485) entries && (sample.check ((3,12),540) entries && (sample.check ((3,13),598) entries && (sample.check ((3,14),640) entries && (sample.check ((3,15),682) entries && (sample.check ((3,16),706) entries && (sample.check ((3,17),727) entries && (sample.check ((3,18),728) entries && (sample.check ((3,19),723) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N23
