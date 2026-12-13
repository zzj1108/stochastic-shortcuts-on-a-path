import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols16_0 : List Nat := columnHints% 51 13 42
private theorem check16_0 : sample.check ((13,42),8442) entries=true := by
  apply check_from_cache sample ((13,42),8442) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 51 13 43
private theorem check16_1 : sample.check ((13,43),8379) entries=true := by
  apply check_from_cache sample ((13,43),8379) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 51 13 44
private theorem check16_2 : sample.check ((13,44),8260) entries=true := by
  apply check_from_cache sample ((13,44),8260) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 51 13 45
private theorem check16_3 : sample.check ((13,45),8119) entries=true := by
  apply check_from_cache sample ((13,45),8119) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 51 13 46
private theorem check16_4 : sample.check ((13,46),7920) entries=true := by
  apply check_from_cache sample ((13,46),7920) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 51 13 47
private theorem check16_5 : sample.check ((13,47),7696) entries=true := by
  apply check_from_cache sample ((13,47),7696) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_6 : sample.check ((13,48),7412) entries=true := by decide +kernel
private theorem check16_7 : sample.check ((14,33),7404) entries=true := by decide +kernel
private def cols16_8 : List Nat := columnHints% 51 14 34
private theorem check16_8 : sample.check ((14,34),7641) entries=true := by
  apply check_from_cache sample ((14,34),7641) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 51 14 35
private theorem check16_9 : sample.check ((14,35),7830) entries=true := by
  apply check_from_cache sample ((14,35),7830) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 51 14 36
private theorem check16_10 : sample.check ((14,36),8010) entries=true := by
  apply check_from_cache sample ((14,36),8010) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 51 14 37
private theorem check16_11 : sample.check ((14,37),8140) entries=true := by
  apply check_from_cache sample ((14,37),8140) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,42),8442) entries && (sample.check ((13,43),8379) entries && (sample.check ((13,44),8260) entries && (sample.check ((13,45),8119) entries && (sample.check ((13,46),7920) entries && (sample.check ((13,47),7696) entries && (sample.check ((13,48),7412) entries && (sample.check ((14,33),7404) entries && (sample.check ((14,34),7641) entries && (sample.check ((14,35),7830) entries && (sample.check ((14,36),8010) entries && (sample.check ((14,37),8140) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N51
