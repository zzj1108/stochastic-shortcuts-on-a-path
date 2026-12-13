import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols22_0 : List Nat := columnHints% 54 14 42
private theorem check22_0 : sample.check ((14,42),10073) entries=true := by
  apply check_from_cache sample ((14,42),10073) cols22_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_1 : List Nat := columnHints% 54 14 43
private theorem check22_1 : sample.check ((14,43),10080) entries=true := by
  apply check_from_cache sample ((14,43),10080) cols22_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_2 : List Nat := columnHints% 54 14 44
private theorem check22_2 : sample.check ((14,44),10069) entries=true := by
  apply check_from_cache sample ((14,44),10069) cols22_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_3 : List Nat := columnHints% 54 14 45
private theorem check22_3 : sample.check ((14,45),10000) entries=true := by
  apply check_from_cache sample ((14,45),10000) cols22_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_4 : List Nat := columnHints% 54 14 46
private theorem check22_4 : sample.check ((14,46),9910) entries=true := by
  apply check_from_cache sample ((14,46),9910) cols22_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_5 : List Nat := columnHints% 54 14 47
private theorem check22_5 : sample.check ((14,47),9760) entries=true := by
  apply check_from_cache sample ((14,47),9760) cols22_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_6 : List Nat := columnHints% 54 14 48
private theorem check22_6 : sample.check ((14,48),9586) entries=true := by
  apply check_from_cache sample ((14,48),9586) cols22_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_7 : List Nat := columnHints% 54 14 49
private theorem check22_7 : sample.check ((14,49),9350) entries=true := by
  apply check_from_cache sample ((14,49),9350) cols22_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_8 : List Nat := columnHints% 54 14 50
private theorem check22_8 : sample.check ((14,50),9087) entries=true := by
  apply check_from_cache sample ((14,50),9087) cols22_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_9 : List Nat := columnHints% 54 14 51
private theorem check22_9 : sample.check ((14,51),8760) entries=true := by
  apply check_from_cache sample ((14,51),8760) cols22_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check22_10 : sample.check ((14,52),8403) entries=true := by decide +kernel
private theorem check22_11 : sample.check ((15,33),8220) entries=true := by decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,42),10073) entries && (sample.check ((14,43),10080) entries && (sample.check ((14,44),10069) entries && (sample.check ((14,45),10000) entries && (sample.check ((14,46),9910) entries && (sample.check ((14,47),9760) entries && (sample.check ((14,48),9586) entries && (sample.check ((14,49),9350) entries && (sample.check ((14,50),9087) entries && (sample.check ((14,51),8760) entries && (sample.check ((14,52),8403) entries && (sample.check ((15,33),8220) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N54
