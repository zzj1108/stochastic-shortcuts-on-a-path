import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private def cols3_0 : List Nat := columnHints% 52 8 45
private theorem check3_0 : sample.check ((8,45),8796) entries=true := by
  apply check_from_cache sample ((8,45),8796) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_1 : sample.check ((8,46),8643) entries=true := by decide +kernel
private theorem check3_2 : sample.check ((9,35),8644) entries=true := by decide +kernel
private def cols3_3 : List Nat := columnHints% 52 9 36
private theorem check3_3 : sample.check ((9,36),8788) entries=true := by
  apply check_from_cache sample ((9,36),8788) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 52 9 37
private theorem check3_4 : sample.check ((9,37),8925) entries=true := by
  apply check_from_cache sample ((9,37),8925) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 52 9 38
private theorem check3_5 : sample.check ((9,38),9016) entries=true := by
  apply check_from_cache sample ((9,38),9016) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 52 9 39
private theorem check3_6 : sample.check ((9,39),9097) entries=true := by
  apply check_from_cache sample ((9,39),9097) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 52 9 40
private theorem check3_7 : sample.check ((9,40),9130) entries=true := by
  apply check_from_cache sample ((9,40),9130) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 52 9 41
private theorem check3_8 : sample.check ((9,41),9150) entries=true := by
  apply check_from_cache sample ((9,41),9150) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 52 9 42
private theorem check3_9 : sample.check ((9,42),9120) entries=true := by
  apply check_from_cache sample ((9,42),9120) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 52 9 43
private theorem check3_10 : sample.check ((9,43),9074) entries=true := by
  apply check_from_cache sample ((9,43),9074) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 52 9 44
private theorem check3_11 : sample.check ((9,44),8976) entries=true := by
  apply check_from_cache sample ((9,44),8976) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,45),8796) entries && (sample.check ((8,46),8643) entries && (sample.check ((9,35),8644) entries && (sample.check ((9,36),8788) entries && (sample.check ((9,37),8925) entries && (sample.check ((9,38),9016) entries && (sample.check ((9,39),9097) entries && (sample.check ((9,40),9130) entries && (sample.check ((9,41),9150) entries && (sample.check ((9,42),9120) entries && (sample.check ((9,43),9074) entries && (sample.check ((9,44),8976) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N52
