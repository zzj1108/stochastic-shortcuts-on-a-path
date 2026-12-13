import Appendix.RC10Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N10
open Cert
private def cols2_0 : List Nat := columnHints% 10 3 8
private theorem check2_0 : sample.check ((3,8),44) entries=true := by
  apply check_from_cache sample ((3,8),44) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 10 3 9
private theorem check2_1 : sample.check ((3,9),41) entries=true := by
  apply check_from_cache sample ((3,9),41) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 10 4 6
private theorem check2_2 : sample.check ((4,6),20) entries=true := by
  apply check_from_cache sample ((4,6),20) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 10 4 7
private theorem check2_3 : sample.check ((4,7),30) entries=true := by
  apply check_from_cache sample ((4,7),30) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 10 4 8
private theorem check2_4 : sample.check ((4,8),37) entries=true := by
  apply check_from_cache sample ((4,8),37) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 10 4 9
private theorem check2_5 : sample.check ((4,9),32) entries=true := by
  apply check_from_cache sample ((4,9),32) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 10 5 7
private theorem check2_6 : sample.check ((5,7),18) entries=true := by
  apply check_from_cache sample ((5,7),18) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 10 5 8
private theorem check2_7 : sample.check ((5,8),24) entries=true := by
  apply check_from_cache sample ((5,8),24) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 10 5 9
private theorem check2_8 : sample.check ((5,9),25) entries=true := by
  apply check_from_cache sample ((5,9),25) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 10 6 8
private theorem check2_9 : sample.check ((6,8),14) entries=true := by
  apply check_from_cache sample ((6,8),14) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 10 6 9
private theorem check2_10 : sample.check ((6,9),14) entries=true := by
  apply check_from_cache sample ((6,9),14) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_11 : sample.check ((7,9),8) entries=true := by decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,8),44) entries && (sample.check ((3,9),41) entries && (sample.check ((4,6),20) entries && (sample.check ((4,7),30) entries && (sample.check ((4,8),37) entries && (sample.check ((4,9),32) entries && (sample.check ((5,7),18) entries && (sample.check ((5,8),24) entries && (sample.check ((5,9),25) entries && (sample.check ((6,8),14) entries && (sample.check ((6,9),14) entries && (sample.check ((7,9),8) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N10
