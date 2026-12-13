import Appendix.RC14Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N14
open Cert
private def cols4_0 : List Nat := columnHints% 14 4 12
private theorem check4_0 : sample.check ((4,12),138) entries=true := by
  apply check_from_cache sample ((4,12),138) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 14 4 13
private theorem check4_1 : sample.check ((4,13),120) entries=true := by
  apply check_from_cache sample ((4,13),120) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 14 5 7
private theorem check4_2 : sample.check ((5,7),42) entries=true := by
  apply check_from_cache sample ((5,7),42) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 14 5 8
private theorem check4_3 : sample.check ((5,8),72) entries=true := by
  apply check_from_cache sample ((5,8),72) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 14 5 9
private theorem check4_4 : sample.check ((5,9),101) entries=true := by
  apply check_from_cache sample ((5,9),101) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 14 5 10
private theorem check4_5 : sample.check ((5,10),116) entries=true := by
  apply check_from_cache sample ((5,10),116) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 14 5 11
private theorem check4_6 : sample.check ((5,11),127) entries=true := by
  apply check_from_cache sample ((5,11),127) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 14 5 12
private theorem check4_7 : sample.check ((5,12),122) entries=true := by
  apply check_from_cache sample ((5,12),122) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 14 5 13
private theorem check4_8 : sample.check ((5,13),110) entries=true := by
  apply check_from_cache sample ((5,13),110) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 14 6 8
private theorem check4_9 : sample.check ((6,8),42) entries=true := by
  apply check_from_cache sample ((6,8),42) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 14 6 9
private theorem check4_10 : sample.check ((6,9),70) entries=true := by
  apply check_from_cache sample ((6,9),70) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 14 6 10
private theorem check4_11 : sample.check ((6,10),95) entries=true := by
  apply check_from_cache sample ((6,10),95) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,12),138) entries && (sample.check ((4,13),120) entries && (sample.check ((5,7),42) entries && (sample.check ((5,8),72) entries && (sample.check ((5,9),101) entries && (sample.check ((5,10),116) entries && (sample.check ((5,11),127) entries && (sample.check ((5,12),122) entries && (sample.check ((5,13),110) entries && (sample.check ((6,8),42) entries && (sample.check ((6,9),70) entries && (sample.check ((6,10),95) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N14
