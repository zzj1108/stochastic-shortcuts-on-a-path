import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols3_0 : List Nat := columnHints% 50 3 37
private theorem check3_0 : sample.check ((3,37),7308) entries=true := by
  apply check_from_cache sample ((3,37),7308) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 50 3 38
private theorem check3_1 : sample.check ((3,38),7344) entries=true := by
  apply check_from_cache sample ((3,38),7344) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 50 3 39
private theorem check3_2 : sample.check ((3,39),7371) entries=true := by
  apply check_from_cache sample ((3,39),7371) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 50 3 40
private theorem check3_3 : sample.check ((3,40),7356) entries=true := by
  apply check_from_cache sample ((3,40),7356) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 50 3 41
private theorem check3_4 : sample.check ((3,41),7329) entries=true := by
  apply check_from_cache sample ((3,41),7329) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 50 3 42
private theorem check3_5 : sample.check ((3,42),7258) entries=true := by
  apply check_from_cache sample ((3,42),7258) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 50 3 43
private theorem check3_6 : sample.check ((3,43),7172) entries=true := by
  apply check_from_cache sample ((3,43),7172) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 50 3 44
private theorem check3_7 : sample.check ((3,44),7040) entries=true := by
  apply check_from_cache sample ((3,44),7040) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 50 3 45
private theorem check3_8 : sample.check ((3,45),6890) entries=true := by
  apply check_from_cache sample ((3,45),6890) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 50 3 46
private theorem check3_9 : sample.check ((3,46),6692) entries=true := by
  apply check_from_cache sample ((3,46),6692) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 50 3 47
private theorem check3_10 : sample.check ((3,47),6473) entries=true := by
  apply check_from_cache sample ((3,47),6473) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 50 4 30
private theorem check3_11 : sample.check ((4,30),6606) entries=true := by
  apply check_from_cache sample ((4,30),6606) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,37),7308) entries && (sample.check ((3,38),7344) entries && (sample.check ((3,39),7371) entries && (sample.check ((3,40),7356) entries && (sample.check ((3,41),7329) entries && (sample.check ((3,42),7258) entries && (sample.check ((3,43),7172) entries && (sample.check ((3,44),7040) entries && (sample.check ((3,45),6890) entries && (sample.check ((3,46),6692) entries && (sample.check ((3,47),6473) entries && (sample.check ((4,30),6606) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N50
