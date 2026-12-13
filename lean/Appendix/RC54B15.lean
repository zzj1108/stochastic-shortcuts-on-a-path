import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols15_0 : List Nat := columnHints% 54 10 42
private theorem check15_0 : sample.check ((10,42),10282) entries=true := by
  apply check_from_cache sample ((10,42),10282) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 54 10 43
private theorem check15_1 : sample.check ((10,43),10272) entries=true := by
  apply check_from_cache sample ((10,43),10272) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 54 10 44
private theorem check15_2 : sample.check ((10,44),10246) entries=true := by
  apply check_from_cache sample ((10,44),10246) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 54 10 45
private theorem check15_3 : sample.check ((10,45),10166) entries=true := by
  apply check_from_cache sample ((10,45),10166) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 54 10 46
private theorem check15_4 : sample.check ((10,46),10067) entries=true := by
  apply check_from_cache sample ((10,46),10067) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 54 10 47
private theorem check15_5 : sample.check ((10,47),9912) entries=true := by
  apply check_from_cache sample ((10,47),9912) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 54 10 48
private theorem check15_6 : sample.check ((10,48),9735) entries=true := by
  apply check_from_cache sample ((10,48),9735) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 54 10 49
private theorem check15_7 : sample.check ((10,49),9500) entries=true := by
  apply check_from_cache sample ((10,49),9500) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 54 10 50
private theorem check15_8 : sample.check ((10,50),9240) entries=true := by
  apply check_from_cache sample ((10,50),9240) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 54 10 51
private theorem check15_9 : sample.check ((10,51),8920) entries=true := by
  apply check_from_cache sample ((10,51),8920) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 54 10 52
private theorem check15_10 : sample.check ((10,52),8572) entries=true := by
  apply check_from_cache sample ((10,52),8572) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 54 11 31
private theorem check15_11 : sample.check ((11,31),8283) entries=true := by
  apply check_from_cache sample ((11,31),8283) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,42),10282) entries && (sample.check ((10,43),10272) entries && (sample.check ((10,44),10246) entries && (sample.check ((10,45),10166) entries && (sample.check ((10,46),10067) entries && (sample.check ((10,47),9912) entries && (sample.check ((10,48),9735) entries && (sample.check ((10,49),9500) entries && (sample.check ((10,50),9240) entries && (sample.check ((10,51),8920) entries && (sample.check ((10,52),8572) entries && (sample.check ((11,31),8283) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N54
