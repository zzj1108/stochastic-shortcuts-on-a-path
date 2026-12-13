import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private def cols5_0 : List Nat := columnHints% 52 10 45
private theorem check5_0 : sample.check ((10,45),8874) entries=true := by
  apply check_from_cache sample ((10,45),8874) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_1 : sample.check ((10,46),8719) entries=true := by decide +kernel
private theorem check5_2 : sample.check ((11,35),8586) entries=true := by decide +kernel
private def cols5_3 : List Nat := columnHints% 52 11 36
private theorem check5_3 : sample.check ((11,36),8744) entries=true := by
  apply check_from_cache sample ((11,36),8744) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 52 11 37
private theorem check5_4 : sample.check ((11,37),8894) entries=true := by
  apply check_from_cache sample ((11,37),8894) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 52 11 38
private theorem check5_5 : sample.check ((11,38),8996) entries=true := by
  apply check_from_cache sample ((11,38),8996) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 52 11 39
private theorem check5_6 : sample.check ((11,39),9087) entries=true := by
  apply check_from_cache sample ((11,39),9087) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 52 11 40
private theorem check5_7 : sample.check ((11,40),9128) entries=true := by
  apply check_from_cache sample ((11,40),9128) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 52 11 41
private theorem check5_8 : sample.check ((11,41),9155) entries=true := by
  apply check_from_cache sample ((11,41),9155) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 52 11 42
private theorem check5_9 : sample.check ((11,42),9130) entries=true := by
  apply check_from_cache sample ((11,42),9130) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 52 11 43
private theorem check5_10 : sample.check ((11,43),9088) entries=true := by
  apply check_from_cache sample ((11,43),9088) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 52 11 44
private theorem check5_11 : sample.check ((11,44),8992) entries=true := by
  apply check_from_cache sample ((11,44),8992) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,45),8874) entries && (sample.check ((10,46),8719) entries && (sample.check ((11,35),8586) entries && (sample.check ((11,36),8744) entries && (sample.check ((11,37),8894) entries && (sample.check ((11,38),8996) entries && (sample.check ((11,39),9087) entries && (sample.check ((11,40),9128) entries && (sample.check ((11,41),9155) entries && (sample.check ((11,42),9130) entries && (sample.check ((11,43),9088) entries && (sample.check ((11,44),8992) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N52
