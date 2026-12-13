import Appendix.RC14Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N14
open Cert
private def cols1_0 : List Nat := columnHints% 14 1 3
private theorem check1_0 : sample.check ((1,3),22) entries=true := by
  apply check_from_cache sample ((1,3),22) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 14 1 4
private theorem check1_1 : sample.check ((1,4),40) entries=true := by
  apply check_from_cache sample ((1,4),40) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 14 1 5
private theorem check1_2 : sample.check ((1,5),65) entries=true := by
  apply check_from_cache sample ((1,5),65) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 14 1 6
private theorem check1_3 : sample.check ((1,6),84) entries=true := by
  apply check_from_cache sample ((1,6),84) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 14 1 7
private theorem check1_4 : sample.check ((1,7),107) entries=true := by
  apply check_from_cache sample ((1,7),107) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 14 1 8
private theorem check1_5 : sample.check ((1,8),122) entries=true := by
  apply check_from_cache sample ((1,8),122) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 14 1 9
private theorem check1_6 : sample.check ((1,9),138) entries=true := by
  apply check_from_cache sample ((1,9),138) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 14 1 10
private theorem check1_7 : sample.check ((1,10),144) entries=true := by
  apply check_from_cache sample ((1,10),144) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 14 1 11
private theorem check1_8 : sample.check ((1,11),148) entries=true := by
  apply check_from_cache sample ((1,11),148) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 14 1 12
private theorem check1_9 : sample.check ((1,12),140) entries=true := by
  apply check_from_cache sample ((1,12),140) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 14 1 13
private theorem check1_10 : sample.check ((1,13),127) entries=true := by
  apply check_from_cache sample ((1,13),127) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 14 2 4
private theorem check1_11 : sample.check ((2,4),30) entries=true := by
  apply check_from_cache sample ((2,4),30) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,3),22) entries && (sample.check ((1,4),40) entries && (sample.check ((1,5),65) entries && (sample.check ((1,6),84) entries && (sample.check ((1,7),107) entries && (sample.check ((1,8),122) entries && (sample.check ((1,9),138) entries && (sample.check ((1,10),144) entries && (sample.check ((1,11),148) entries && (sample.check ((1,12),140) entries && (sample.check ((1,13),127) entries && (sample.check ((2,4),30) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N14
