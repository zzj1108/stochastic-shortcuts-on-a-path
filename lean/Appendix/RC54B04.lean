import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols4_0 : List Nat := columnHints% 54 4 39
private theorem check4_0 : sample.check ((4,39),9350) entries=true := by
  apply check_from_cache sample ((4,39),9350) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 54 4 40
private theorem check4_1 : sample.check ((4,40),9437) entries=true := by
  apply check_from_cache sample ((4,40),9437) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 54 4 41
private theorem check4_2 : sample.check ((4,41),9480) entries=true := by
  apply check_from_cache sample ((4,41),9480) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 54 4 42
private theorem check4_3 : sample.check ((4,42),9513) entries=true := by
  apply check_from_cache sample ((4,42),9513) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 54 4 43
private theorem check4_4 : sample.check ((4,43),9500) entries=true := by
  apply check_from_cache sample ((4,43),9500) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 54 4 44
private theorem check4_5 : sample.check ((4,44),9474) entries=true := by
  apply check_from_cache sample ((4,44),9474) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 54 4 45
private theorem check4_6 : sample.check ((4,45),9400) entries=true := by
  apply check_from_cache sample ((4,45),9400) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 54 4 46
private theorem check4_7 : sample.check ((4,46),9310) entries=true := by
  apply check_from_cache sample ((4,46),9310) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 54 4 47
private theorem check4_8 : sample.check ((4,47),9170) entries=true := by
  apply check_from_cache sample ((4,47),9170) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 54 4 48
private theorem check4_9 : sample.check ((4,48),9011) entries=true := by
  apply check_from_cache sample ((4,48),9011) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 54 4 49
private theorem check4_10 : sample.check ((4,49),8800) entries=true := by
  apply check_from_cache sample ((4,49),8800) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 54 4 50
private theorem check4_11 : sample.check ((4,50),8567) entries=true := by
  apply check_from_cache sample ((4,50),8567) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,39),9350) entries && (sample.check ((4,40),9437) entries && (sample.check ((4,41),9480) entries && (sample.check ((4,42),9513) entries && (sample.check ((4,43),9500) entries && (sample.check ((4,44),9474) entries && (sample.check ((4,45),9400) entries && (sample.check ((4,46),9310) entries && (sample.check ((4,47),9170) entries && (sample.check ((4,48),9011) entries && (sample.check ((4,49),8800) entries && (sample.check ((4,50),8567) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N54
