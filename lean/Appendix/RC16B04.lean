import Appendix.RC16Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private def cols4_0 : List Nat := columnHints% 16 3 14
private theorem check4_0 : sample.check ((3,14),220) entries=true := by
  apply check_from_cache sample ((3,14),220) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 16 3 15
private theorem check4_1 : sample.check ((3,15),199) entries=true := by
  apply check_from_cache sample ((3,15),199) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 16 4 6
private theorem check4_2 : sample.check ((4,6),50) entries=true := by
  apply check_from_cache sample ((4,6),50) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 16 4 7
private theorem check4_3 : sample.check ((4,7),90) entries=true := by
  apply check_from_cache sample ((4,7),90) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 16 4 8
private theorem check4_4 : sample.check ((4,8),133) entries=true := by
  apply check_from_cache sample ((4,8),133) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 16 4 9
private theorem check4_5 : sample.check ((4,9),164) entries=true := by
  apply check_from_cache sample ((4,9),164) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 16 4 10
private theorem check4_6 : sample.check ((4,10),195) entries=true := by
  apply check_from_cache sample ((4,10),195) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 16 4 11
private theorem check4_7 : sample.check ((4,11),212) entries=true := by
  apply check_from_cache sample ((4,11),212) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 16 4 12
private theorem check4_8 : sample.check ((4,12),226) entries=true := by
  apply check_from_cache sample ((4,12),226) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 16 4 13
private theorem check4_9 : sample.check ((4,13),224) entries=true := by
  apply check_from_cache sample ((4,13),224) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 16 4 14
private theorem check4_10 : sample.check ((4,14),216) entries=true := by
  apply check_from_cache sample ((4,14),216) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 16 4 15
private theorem check4_11 : sample.check ((4,15),190) entries=true := by
  apply check_from_cache sample ((4,15),190) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,14),220) entries && (sample.check ((3,15),199) entries && (sample.check ((4,6),50) entries && (sample.check ((4,7),90) entries && (sample.check ((4,8),133) entries && (sample.check ((4,9),164) entries && (sample.check ((4,10),195) entries && (sample.check ((4,11),212) entries && (sample.check ((4,12),226) entries && (sample.check ((4,13),224) entries && (sample.check ((4,14),216) entries && (sample.check ((4,15),190) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N16
