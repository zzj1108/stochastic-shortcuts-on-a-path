import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols18_0 : List Nat := columnHints% 58 13 46
private theorem check18_0 : sample.check ((13,46),12736) entries=true := by
  apply check_from_cache sample ((13,46),12736) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 58 13 47
private theorem check18_1 : sample.check ((13,47),12722) entries=true := by
  apply check_from_cache sample ((13,47),12722) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 58 13 48
private theorem check18_2 : sample.check ((13,48),12648) entries=true := by
  apply check_from_cache sample ((13,48),12648) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 58 13 49
private theorem check18_3 : sample.check ((13,49),12553) entries=true := by
  apply check_from_cache sample ((13,49),12553) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 58 13 50
private theorem check18_4 : sample.check ((13,50),12396) entries=true := by
  apply check_from_cache sample ((13,50),12396) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 58 13 51
private theorem check18_5 : sample.check ((13,51),12215) entries=true := by
  apply check_from_cache sample ((13,51),12215) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 58 13 52
private theorem check18_6 : sample.check ((13,52),11970) entries=true := by
  apply check_from_cache sample ((13,52),11970) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 58 13 53
private theorem check18_7 : sample.check ((13,53),11698) entries=true := by
  apply check_from_cache sample ((13,53),11698) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 58 13 54
private theorem check18_8 : sample.check ((13,54),11360) entries=true := by
  apply check_from_cache sample ((13,54),11360) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 58 13 55
private theorem check18_9 : sample.check ((13,55),10992) entries=true := by
  apply check_from_cache sample ((13,55),10992) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 58 14 36
private theorem check18_10 : sample.check ((14,36),10915) entries=true := by
  apply check_from_cache sample ((14,36),10915) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 58 14 37
private theorem check18_11 : sample.check ((14,37),11220) entries=true := by
  apply check_from_cache sample ((14,37),11220) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,46),12736) entries && (sample.check ((13,47),12722) entries && (sample.check ((13,48),12648) entries && (sample.check ((13,49),12553) entries && (sample.check ((13,50),12396) entries && (sample.check ((13,51),12215) entries && (sample.check ((13,52),11970) entries && (sample.check ((13,53),11698) entries && (sample.check ((13,54),11360) entries && (sample.check ((13,55),10992) entries && (sample.check ((14,36),10915) entries && (sample.check ((14,37),11220) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N58
