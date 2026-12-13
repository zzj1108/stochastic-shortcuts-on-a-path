import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols3_0 : List Nat := columnHints% 54 3 45
private theorem check3_0 : sample.check ((3,45),9146) entries=true := by
  apply check_from_cache sample ((3,45),9146) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 54 3 46
private theorem check3_1 : sample.check ((3,46),9044) entries=true := by
  apply check_from_cache sample ((3,46),9044) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 54 3 47
private theorem check3_2 : sample.check ((3,47),8925) entries=true := by
  apply check_from_cache sample ((3,47),8925) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 54 3 48
private theorem check3_3 : sample.check ((3,48),8756) entries=true := by
  apply check_from_cache sample ((3,48),8756) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 54 3 49
private theorem check3_4 : sample.check ((3,49),8567) entries=true := by
  apply check_from_cache sample ((3,49),8567) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 54 3 50
private theorem check3_5 : sample.check ((3,50),8326) entries=true := by
  apply check_from_cache sample ((3,50),8326) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 54 4 33
private theorem check3_6 : sample.check ((4,33),8400) entries=true := by
  apply check_from_cache sample ((4,33),8400) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 54 4 34
private theorem check3_7 : sample.check ((4,34),8619) entries=true := by
  apply check_from_cache sample ((4,34),8619) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 54 4 35
private theorem check3_8 : sample.check ((4,35),8800) entries=true := by
  apply check_from_cache sample ((4,35),8800) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 54 4 36
private theorem check3_9 : sample.check ((4,36),8980) entries=true := by
  apply check_from_cache sample ((4,36),8980) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 54 4 37
private theorem check3_10 : sample.check ((4,37),9120) entries=true := by
  apply check_from_cache sample ((4,37),9120) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 54 4 38
private theorem check3_11 : sample.check ((4,38),9256) entries=true := by
  apply check_from_cache sample ((4,38),9256) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,45),9146) entries && (sample.check ((3,46),9044) entries && (sample.check ((3,47),8925) entries && (sample.check ((3,48),8756) entries && (sample.check ((3,49),8567) entries && (sample.check ((3,50),8326) entries && (sample.check ((4,33),8400) entries && (sample.check ((4,34),8619) entries && (sample.check ((4,35),8800) entries && (sample.check ((4,36),8980) entries && (sample.check ((4,37),9120) entries && (sample.check ((4,38),9256) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N54
