import Appendix.RC11Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N11
open Cert
private def cols2_0 : List Nat := columnHints% 11 3 5
private theorem check2_0 : sample.check ((3,5),24) entries=true := by
  apply check_from_cache sample ((3,5),24) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 11 3 6
private theorem check2_1 : sample.check ((3,6),40) entries=true := by
  apply check_from_cache sample ((3,6),40) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 11 3 7
private theorem check2_2 : sample.check ((3,7),56) entries=true := by
  apply check_from_cache sample ((3,7),56) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 11 3 8
private theorem check2_3 : sample.check ((3,8),62) entries=true := by
  apply check_from_cache sample ((3,8),62) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 11 3 9
private theorem check2_4 : sample.check ((3,9),65) entries=true := by
  apply check_from_cache sample ((3,9),65) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 11 3 10
private theorem check2_5 : sample.check ((3,10),56) entries=true := by
  apply check_from_cache sample ((3,10),56) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 11 4 6
private theorem check2_6 : sample.check ((4,6),25) entries=true := by
  apply check_from_cache sample ((4,6),25) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 11 4 7
private theorem check2_7 : sample.check ((4,7),40) entries=true := by
  apply check_from_cache sample ((4,7),40) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 11 4 8
private theorem check2_8 : sample.check ((4,8),53) entries=true := by
  apply check_from_cache sample ((4,8),53) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 11 4 9
private theorem check2_9 : sample.check ((4,9),54) entries=true := by
  apply check_from_cache sample ((4,9),54) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 11 4 10
private theorem check2_10 : sample.check ((4,10),50) entries=true := by
  apply check_from_cache sample ((4,10),50) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_11 : sample.check ((5,7),24) entries=true := by decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,5),24) entries && (sample.check ((3,6),40) entries && (sample.check ((3,7),56) entries && (sample.check ((3,8),62) entries && (sample.check ((3,9),65) entries && (sample.check ((3,10),56) entries && (sample.check ((4,6),25) entries && (sample.check ((4,7),40) entries && (sample.check ((4,8),53) entries && (sample.check ((4,9),54) entries && (sample.check ((4,10),50) entries && (sample.check ((5,7),24) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N11
