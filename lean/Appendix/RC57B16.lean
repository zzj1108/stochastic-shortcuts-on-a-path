import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols16_0 : List Nat := columnHints% 57 13 46
private theorem check16_0 : sample.check ((13,46),12048) entries=true := by
  apply check_from_cache sample ((13,46),12048) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 57 13 47
private theorem check16_1 : sample.check ((13,47),12004) entries=true := by
  apply check_from_cache sample ((13,47),12004) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 57 13 48
private theorem check16_2 : sample.check ((13,48),11900) entries=true := by
  apply check_from_cache sample ((13,48),11900) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 57 13 49
private theorem check16_3 : sample.check ((13,49),11774) entries=true := by
  apply check_from_cache sample ((13,49),11774) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 57 13 50
private theorem check16_4 : sample.check ((13,50),11586) entries=true := by
  apply check_from_cache sample ((13,50),11586) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 57 13 51
private theorem check16_5 : sample.check ((13,51),11373) entries=true := by
  apply check_from_cache sample ((13,51),11373) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 57 13 52
private theorem check16_6 : sample.check ((13,52),11096) entries=true := by
  apply check_from_cache sample ((13,52),11096) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 57 13 53
private theorem check16_7 : sample.check ((13,53),10791) entries=true := by
  apply check_from_cache sample ((13,53),10791) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_8 : sample.check ((13,54),10420) entries=true := by decide +kernel
private theorem check16_9 : sample.check ((14,36),10500) entries=true := by decide +kernel
private def cols16_10 : List Nat := columnHints% 57 14 37
private theorem check16_10 : sample.check ((14,37),10780) entries=true := by
  apply check_from_cache sample ((14,37),10780) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 57 14 38
private theorem check16_11 : sample.check ((14,38),11054) entries=true := by
  apply check_from_cache sample ((14,38),11054) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,46),12048) entries && (sample.check ((13,47),12004) entries && (sample.check ((13,48),11900) entries && (sample.check ((13,49),11774) entries && (sample.check ((13,50),11586) entries && (sample.check ((13,51),11373) entries && (sample.check ((13,52),11096) entries && (sample.check ((13,53),10791) entries && (sample.check ((13,54),10420) entries && (sample.check ((14,36),10500) entries && (sample.check ((14,37),10780) entries && (sample.check ((14,38),11054) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N57
