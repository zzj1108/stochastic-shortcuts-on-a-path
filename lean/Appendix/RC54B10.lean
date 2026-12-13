import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols10_0 : List Nat := columnHints% 54 7 48
private theorem check10_0 : sample.check ((7,48),9520) entries=true := by
  apply check_from_cache sample ((7,48),9520) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 54 7 49
private theorem check10_1 : sample.check ((7,49),9310) entries=true := by
  apply check_from_cache sample ((7,49),9310) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 54 7 50
private theorem check10_2 : sample.check ((7,50),9044) entries=true := by
  apply check_from_cache sample ((7,50),9044) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 54 7 51
private theorem check10_3 : sample.check ((7,51),8753) entries=true := by
  apply check_from_cache sample ((7,51),8753) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 54 7 52
private theorem check10_4 : sample.check ((7,52),8404) entries=true := by
  apply check_from_cache sample ((7,52),8404) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 54 8 31
private theorem check10_5 : sample.check ((8,31),8404) entries=true := by
  apply check_from_cache sample ((8,31),8404) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 54 8 32
private theorem check10_6 : sample.check ((8,32),8690) entries=true := by
  apply check_from_cache sample ((8,32),8690) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 54 8 33
private theorem check10_7 : sample.check ((8,33),8936) entries=true := by
  apply check_from_cache sample ((8,33),8936) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 54 8 34
private theorem check10_8 : sample.check ((8,34),9182) entries=true := by
  apply check_from_cache sample ((8,34),9182) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 54 8 35
private theorem check10_9 : sample.check ((8,35),9386) entries=true := by
  apply check_from_cache sample ((8,35),9386) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 54 8 36
private theorem check10_10 : sample.check ((8,36),9587) entries=true := by
  apply check_from_cache sample ((8,36),9587) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 54 8 37
private theorem check10_11 : sample.check ((8,37),9744) entries=true := by
  apply check_from_cache sample ((8,37),9744) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,48),9520) entries && (sample.check ((7,49),9310) entries && (sample.check ((7,50),9044) entries && (sample.check ((7,51),8753) entries && (sample.check ((7,52),8404) entries && (sample.check ((8,31),8404) entries && (sample.check ((8,32),8690) entries && (sample.check ((8,33),8936) entries && (sample.check ((8,34),9182) entries && (sample.check ((8,35),9386) entries && (sample.check ((8,36),9587) entries && (sample.check ((8,37),9744) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N54
