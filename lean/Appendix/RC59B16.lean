import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols16_0 : List Nat := columnHints% 59 13 53
private theorem check16_0 : sample.check ((13,53),12605) entries=true := by
  apply check_from_cache sample ((13,53),12605) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 59 13 54
private theorem check16_1 : sample.check ((13,54),12300) entries=true := by
  apply check_from_cache sample ((13,54),12300) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 59 13 55
private theorem check16_2 : sample.check ((13,55),11966) entries=true := by
  apply check_from_cache sample ((13,55),11966) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_3 : sample.check ((14,37),11660) entries=true := by decide +kernel
private def cols16_4 : List Nat := columnHints% 59 14 38
private theorem check16_4 : sample.check ((14,38),11986) entries=true := by
  apply check_from_cache sample ((14,38),11986) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 59 14 39
private theorem check16_5 : sample.check ((14,39),12260) entries=true := by
  apply check_from_cache sample ((14,39),12260) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 59 14 40
private theorem check16_6 : sample.check ((14,40),12527) entries=true := by
  apply check_from_cache sample ((14,40),12527) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 59 14 41
private theorem check16_7 : sample.check ((14,41),12740) entries=true := by
  apply check_from_cache sample ((14,41),12740) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 59 14 42
private theorem check16_8 : sample.check ((14,42),12943) entries=true := by
  apply check_from_cache sample ((14,42),12943) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 59 14 43
private theorem check16_9 : sample.check ((14,43),13090) entries=true := by
  apply check_from_cache sample ((14,43),13090) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 59 14 44
private theorem check16_10 : sample.check ((14,44),13224) entries=true := by
  apply check_from_cache sample ((14,44),13224) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 59 14 45
private theorem check16_11 : sample.check ((14,45),13300) entries=true := by
  apply check_from_cache sample ((14,45),13300) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,53),12605) entries && (sample.check ((13,54),12300) entries && (sample.check ((13,55),11966) entries && (sample.check ((14,37),11660) entries && (sample.check ((14,38),11986) entries && (sample.check ((14,39),12260) entries && (sample.check ((14,40),12527) entries && (sample.check ((14,41),12740) entries && (sample.check ((14,42),12943) entries && (sample.check ((14,43),13090) entries && (sample.check ((14,44),13224) entries && (sample.check ((14,45),13300) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N59
