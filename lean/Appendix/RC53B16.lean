import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols16_0 : List Nat := columnHints% 53 13 39
private theorem check16_0 : sample.check ((13,39),9438) entries=true := by
  apply check_from_cache sample ((13,39),9438) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 53 13 40
private theorem check16_1 : sample.check ((13,40),9516) entries=true := by
  apply check_from_cache sample ((13,40),9516) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 53 13 41
private theorem check16_2 : sample.check ((13,41),9580) entries=true := by
  apply check_from_cache sample ((13,41),9580) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 53 13 42
private theorem check16_3 : sample.check ((13,42),9590) entries=true := by
  apply check_from_cache sample ((13,42),9590) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 53 13 43
private theorem check16_4 : sample.check ((13,43),9583) entries=true := by
  apply check_from_cache sample ((13,43),9583) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 53 13 44
private theorem check16_5 : sample.check ((13,44),9520) entries=true := by
  apply check_from_cache sample ((13,44),9520) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 53 13 45
private theorem check16_6 : sample.check ((13,45),9437) entries=true := by
  apply check_from_cache sample ((13,45),9437) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 53 13 46
private theorem check16_7 : sample.check ((13,46),9296) entries=true := by
  apply check_from_cache sample ((13,46),9296) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 53 13 47
private theorem check16_8 : sample.check ((13,47),9132) entries=true := by
  apply check_from_cache sample ((13,47),9132) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 53 13 48
private theorem check16_9 : sample.check ((13,48),8908) entries=true := by
  apply check_from_cache sample ((13,48),8908) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 53 13 49
private theorem check16_10 : sample.check ((13,49),8658) entries=true := by
  apply check_from_cache sample ((13,49),8658) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_11 : sample.check ((13,50),8346) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,39),9438) entries && (sample.check ((13,40),9516) entries && (sample.check ((13,41),9580) entries && (sample.check ((13,42),9590) entries && (sample.check ((13,43),9583) entries && (sample.check ((13,44),9520) entries && (sample.check ((13,45),9437) entries && (sample.check ((13,46),9296) entries && (sample.check ((13,47),9132) entries && (sample.check ((13,48),8908) entries && (sample.check ((13,49),8658) entries && (sample.check ((13,50),8346) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N53
