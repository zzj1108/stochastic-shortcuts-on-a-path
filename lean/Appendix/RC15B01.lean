import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private def cols1_0 : List Nat := columnHints% 15 0 14
private theorem check1_0 : sample.check ((0,14),140) entries=true := by
  apply check_from_cache sample ((0,14),140) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 15 1 3
private theorem check1_1 : sample.check ((1,3),24) entries=true := by
  apply check_from_cache sample ((1,3),24) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 15 1 4
private theorem check1_2 : sample.check ((1,4),44) entries=true := by
  apply check_from_cache sample ((1,4),44) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 15 1 5
private theorem check1_3 : sample.check ((1,5),72) entries=true := by
  apply check_from_cache sample ((1,5),72) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 15 1 6
private theorem check1_4 : sample.check ((1,6),94) entries=true := by
  apply check_from_cache sample ((1,6),94) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 15 1 7
private theorem check1_5 : sample.check ((1,7),121) entries=true := by
  apply check_from_cache sample ((1,7),121) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 15 1 8
private theorem check1_6 : sample.check ((1,8),140) entries=true := by
  apply check_from_cache sample ((1,8),140) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 15 1 9
private theorem check1_7 : sample.check ((1,9),161) entries=true := by
  apply check_from_cache sample ((1,9),161) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 15 1 10
private theorem check1_8 : sample.check ((1,10),172) entries=true := by
  apply check_from_cache sample ((1,10),172) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 15 1 11
private theorem check1_9 : sample.check ((1,11),182) entries=true := by
  apply check_from_cache sample ((1,11),182) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 15 1 12
private theorem check1_10 : sample.check ((1,12),180) entries=true := by
  apply check_from_cache sample ((1,12),180) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 15 1 13
private theorem check1_11 : sample.check ((1,13),174) entries=true := by
  apply check_from_cache sample ((1,13),174) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,14),140) entries && (sample.check ((1,3),24) entries && (sample.check ((1,4),44) entries && (sample.check ((1,5),72) entries && (sample.check ((1,6),94) entries && (sample.check ((1,7),121) entries && (sample.check ((1,8),140) entries && (sample.check ((1,9),161) entries && (sample.check ((1,10),172) entries && (sample.check ((1,11),182) entries && (sample.check ((1,12),180) entries && (sample.check ((1,13),174) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N15
