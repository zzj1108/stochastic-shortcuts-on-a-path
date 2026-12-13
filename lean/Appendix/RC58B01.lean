import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols1_0 : List Nat := columnHints% 58 3 41
private theorem check1_0 : sample.check ((3,41),11105) entries=true := by
  apply check_from_cache sample ((3,41),11105) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 58 3 42
private theorem check1_1 : sample.check ((3,42),11210) entries=true := by
  apply check_from_cache sample ((3,42),11210) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 58 3 43
private theorem check1_2 : sample.check ((3,43),11308) entries=true := by
  apply check_from_cache sample ((3,43),11308) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 58 3 44
private theorem check1_3 : sample.check ((3,44),11360) entries=true := by
  apply check_from_cache sample ((3,44),11360) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 58 3 45
private theorem check1_4 : sample.check ((3,45),11402) entries=true := by
  apply check_from_cache sample ((3,45),11402) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 58 3 46
private theorem check1_5 : sample.check ((3,46),11396) entries=true := by
  apply check_from_cache sample ((3,46),11396) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 58 3 47
private theorem check1_6 : sample.check ((3,47),11377) entries=true := by
  apply check_from_cache sample ((3,47),11377) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 58 3 48
private theorem check1_7 : sample.check ((3,48),11308) entries=true := by
  apply check_from_cache sample ((3,48),11308) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 58 3 49
private theorem check1_8 : sample.check ((3,49),11223) entries=true := by
  apply check_from_cache sample ((3,49),11223) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 58 3 50
private theorem check1_9 : sample.check ((3,50),11086) entries=true := by
  apply check_from_cache sample ((3,50),11086) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 58 3 51
private theorem check1_10 : sample.check ((3,51),10930) entries=true := by
  apply check_from_cache sample ((3,51),10930) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 58 3 52
private theorem check1_11 : sample.check ((3,52),10720) entries=true := by
  apply check_from_cache sample ((3,52),10720) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,41),11105) entries && (sample.check ((3,42),11210) entries && (sample.check ((3,43),11308) entries && (sample.check ((3,44),11360) entries && (sample.check ((3,45),11402) entries && (sample.check ((3,46),11396) entries && (sample.check ((3,47),11377) entries && (sample.check ((3,48),11308) entries && (sample.check ((3,49),11223) entries && (sample.check ((3,50),11086) entries && (sample.check ((3,51),10930) entries && (sample.check ((3,52),10720) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N58
