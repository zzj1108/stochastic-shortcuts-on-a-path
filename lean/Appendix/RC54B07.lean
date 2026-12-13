import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols7_0 : List Nat := columnHints% 54 6 34
private theorem check7_0 : sample.check ((6,34),8993) entries=true := by
  apply check_from_cache sample ((6,34),8993) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 54 6 35
private theorem check7_1 : sample.check ((6,35),9184) entries=true := by
  apply check_from_cache sample ((6,35),9184) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 54 6 36
private theorem check7_2 : sample.check ((6,36),9373) entries=true := by
  apply check_from_cache sample ((6,36),9373) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 54 6 37
private theorem check7_3 : sample.check ((6,37),9520) entries=true := by
  apply check_from_cache sample ((6,37),9520) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 54 6 38
private theorem check7_4 : sample.check ((6,38),9662) entries=true := by
  apply check_from_cache sample ((6,38),9662) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 54 6 39
private theorem check7_5 : sample.check ((6,39),9760) entries=true := by
  apply check_from_cache sample ((6,39),9760) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 54 6 40
private theorem check7_6 : sample.check ((6,40),9850) entries=true := by
  apply check_from_cache sample ((6,40),9850) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 54 6 41
private theorem check7_7 : sample.check ((6,41),9894) entries=true := by
  apply check_from_cache sample ((6,41),9894) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 54 6 42
private theorem check7_8 : sample.check ((6,42),9927) entries=true := by
  apply check_from_cache sample ((6,42),9927) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 54 6 43
private theorem check7_9 : sample.check ((6,43),9912) entries=true := by
  apply check_from_cache sample ((6,43),9912) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 54 6 44
private theorem check7_10 : sample.check ((6,44),9883) entries=true := by
  apply check_from_cache sample ((6,44),9883) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 54 6 45
private theorem check7_11 : sample.check ((6,45),9804) entries=true := by
  apply check_from_cache sample ((6,45),9804) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,34),8993) entries && (sample.check ((6,35),9184) entries && (sample.check ((6,36),9373) entries && (sample.check ((6,37),9520) entries && (sample.check ((6,38),9662) entries && (sample.check ((6,39),9760) entries && (sample.check ((6,40),9850) entries && (sample.check ((6,41),9894) entries && (sample.check ((6,42),9927) entries && (sample.check ((6,43),9912) entries && (sample.check ((6,44),9883) entries && (sample.check ((6,45),9804) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N54
