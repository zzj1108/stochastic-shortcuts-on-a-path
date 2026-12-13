import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols1_0 : List Nat := columnHints% 57 3 47
private theorem check1_0 : sample.check ((3,47),10764) entries=true := by
  apply check_from_cache sample ((3,47),10764) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 57 3 48
private theorem check1_1 : sample.check ((3,48),10670) entries=true := by
  apply check_from_cache sample ((3,48),10670) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 57 3 49
private theorem check1_2 : sample.check ((3,49),10559) entries=true := by
  apply check_from_cache sample ((3,49),10559) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 57 3 50
private theorem check1_3 : sample.check ((3,50),10396) entries=true := by
  apply check_from_cache sample ((3,50),10396) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 57 4 38
private theorem check1_4 : sample.check ((4,38),10519) entries=true := by
  apply check_from_cache sample ((4,38),10519) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 57 4 39
private theorem check1_5 : sample.check ((4,39),10676) entries=true := by
  apply check_from_cache sample ((4,39),10676) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 57 4 40
private theorem check1_6 : sample.check ((4,40),10829) entries=true := by
  apply check_from_cache sample ((4,40),10829) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 57 4 41
private theorem check1_7 : sample.check ((4,41),10938) entries=true := by
  apply check_from_cache sample ((4,41),10938) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 57 4 42
private theorem check1_8 : sample.check ((4,42),11040) entries=true := by
  apply check_from_cache sample ((4,42),11040) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 57 4 43
private theorem check1_9 : sample.check ((4,43),11096) entries=true := by
  apply check_from_cache sample ((4,43),11096) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 57 4 44
private theorem check1_10 : sample.check ((4,44),11142) entries=true := by
  apply check_from_cache sample ((4,44),11142) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 57 4 45
private theorem check1_11 : sample.check ((4,45),11140) entries=true := by
  apply check_from_cache sample ((4,45),11140) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,47),10764) entries && (sample.check ((3,48),10670) entries && (sample.check ((3,49),10559) entries && (sample.check ((3,50),10396) entries && (sample.check ((4,38),10519) entries && (sample.check ((4,39),10676) entries && (sample.check ((4,40),10829) entries && (sample.check ((4,41),10938) entries && (sample.check ((4,42),11040) entries && (sample.check ((4,43),11096) entries && (sample.check ((4,44),11142) entries && (sample.check ((4,45),11140) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N57
