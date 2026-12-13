import Appendix.RC14Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N14
open Cert
private def cols2_0 : List Nat := columnHints% 14 2 5
private theorem check2_0 : sample.check ((2,5),54) entries=true := by
  apply check_from_cache sample ((2,5),54) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 14 2 6
private theorem check2_1 : sample.check ((2,6),83) entries=true := by
  apply check_from_cache sample ((2,6),83) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 14 2 7
private theorem check2_2 : sample.check ((2,7),104) entries=true := by
  apply check_from_cache sample ((2,7),104) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 14 2 8
private theorem check2_3 : sample.check ((2,8),127) entries=true := by
  apply check_from_cache sample ((2,8),127) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 14 2 9
private theorem check2_4 : sample.check ((2,9),140) entries=true := by
  apply check_from_cache sample ((2,9),140) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 14 2 10
private theorem check2_5 : sample.check ((2,10),152) entries=true := by
  apply check_from_cache sample ((2,10),152) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 14 2 11
private theorem check2_6 : sample.check ((2,11),152) entries=true := by
  apply check_from_cache sample ((2,11),152) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 14 2 12
private theorem check2_7 : sample.check ((2,12),148) entries=true := by
  apply check_from_cache sample ((2,12),148) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 14 2 13
private theorem check2_8 : sample.check ((2,13),130) entries=true := by
  apply check_from_cache sample ((2,13),130) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 14 3 5
private theorem check2_9 : sample.check ((3,5),36) entries=true := by
  apply check_from_cache sample ((3,5),36) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 14 3 6
private theorem check2_10 : sample.check ((3,6),64) entries=true := by
  apply check_from_cache sample ((3,6),64) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 14 3 7
private theorem check2_11 : sample.check ((3,7),95) entries=true := by
  apply check_from_cache sample ((3,7),95) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,5),54) entries && (sample.check ((2,6),83) entries && (sample.check ((2,7),104) entries && (sample.check ((2,8),127) entries && (sample.check ((2,9),140) entries && (sample.check ((2,10),152) entries && (sample.check ((2,11),152) entries && (sample.check ((2,12),148) entries && (sample.check ((2,13),130) entries && (sample.check ((3,5),36) entries && (sample.check ((3,6),64) entries && (sample.check ((3,7),95) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N14
