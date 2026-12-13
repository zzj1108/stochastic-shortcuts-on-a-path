import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols16_0 : List Nat := columnHints% 54 11 32
private theorem check16_0 : sample.check ((11,32),8580) entries=true := by
  apply check_from_cache sample ((11,32),8580) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 54 11 33
private theorem check16_1 : sample.check ((11,33),8877) entries=true := by
  apply check_from_cache sample ((11,33),8877) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 54 11 34
private theorem check16_2 : sample.check ((11,34),9130) entries=true := by
  apply check_from_cache sample ((11,34),9130) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 54 11 35
private theorem check16_3 : sample.check ((11,35),9380) entries=true := by
  apply check_from_cache sample ((11,35),9380) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 54 11 36
private theorem check16_4 : sample.check ((11,36),9584) entries=true := by
  apply check_from_cache sample ((11,36),9584) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 54 11 37
private theorem check16_5 : sample.check ((11,37),9782) entries=true := by
  apply check_from_cache sample ((11,37),9782) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 54 11 38
private theorem check16_6 : sample.check ((11,38),9932) entries=true := by
  apply check_from_cache sample ((11,38),9932) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 54 11 39
private theorem check16_7 : sample.check ((11,39),10073) entries=true := by
  apply check_from_cache sample ((11,39),10073) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 54 11 40
private theorem check16_8 : sample.check ((11,40),10164) entries=true := by
  apply check_from_cache sample ((11,40),10164) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 54 11 41
private theorem check16_9 : sample.check ((11,41),10243) entries=true := by
  apply check_from_cache sample ((11,41),10243) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 54 11 42
private theorem check16_10 : sample.check ((11,42),10270) entries=true := by
  apply check_from_cache sample ((11,42),10270) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 54 11 43
private theorem check16_11 : sample.check ((11,43),10282) entries=true := by
  apply check_from_cache sample ((11,43),10282) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,32),8580) entries && (sample.check ((11,33),8877) entries && (sample.check ((11,34),9130) entries && (sample.check ((11,35),9380) entries && (sample.check ((11,36),9584) entries && (sample.check ((11,37),9782) entries && (sample.check ((11,38),9932) entries && (sample.check ((11,39),10073) entries && (sample.check ((11,40),10164) entries && (sample.check ((11,41),10243) entries && (sample.check ((11,42),10270) entries && (sample.check ((11,43),10282) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N54
