import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols8_0 : List Nat := columnHints% 56 13 46
private theorem check8_0 : sample.check ((13,46),11360) entries=true := by
  apply check_from_cache sample ((13,46),11360) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 56 13 47
private theorem check8_1 : sample.check ((13,47),11286) entries=true := by
  apply check_from_cache sample ((13,47),11286) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 56 13 48
private theorem check8_2 : sample.check ((13,48),11152) entries=true := by
  apply check_from_cache sample ((13,48),11152) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 56 13 49
private theorem check8_3 : sample.check ((13,49),10995) entries=true := by
  apply check_from_cache sample ((13,49),10995) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_4 : sample.check ((13,50),10776) entries=true := by decide +kernel
private theorem check8_5 : sample.check ((14,39),10784) entries=true := by decide +kernel
private def cols8_6 : List Nat := columnHints% 56 14 40
private theorem check8_6 : sample.check ((14,40),10970) entries=true := by
  apply check_from_cache sample ((14,40),10970) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 56 14 41
private theorem check8_7 : sample.check ((14,41),11102) entries=true := by
  apply check_from_cache sample ((14,41),11102) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 56 14 42
private theorem check8_8 : sample.check ((14,42),11221) entries=true := by
  apply check_from_cache sample ((14,42),11221) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 56 14 43
private theorem check8_9 : sample.check ((14,43),11284) entries=true := by
  apply check_from_cache sample ((14,43),11284) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 56 14 44
private theorem check8_10 : sample.check ((14,44),11331) entries=true := by
  apply check_from_cache sample ((14,44),11331) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 56 14 45
private theorem check8_11 : sample.check ((14,45),11320) entries=true := by
  apply check_from_cache sample ((14,45),11320) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,46),11360) entries && (sample.check ((13,47),11286) entries && (sample.check ((13,48),11152) entries && (sample.check ((13,49),10995) entries && (sample.check ((13,50),10776) entries && (sample.check ((14,39),10784) entries && (sample.check ((14,40),10970) entries && (sample.check ((14,41),11102) entries && (sample.check ((14,42),11221) entries && (sample.check ((14,43),11284) entries && (sample.check ((14,44),11331) entries && (sample.check ((14,45),11320) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N56
