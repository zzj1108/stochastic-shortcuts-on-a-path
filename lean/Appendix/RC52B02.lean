import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private def cols2_0 : List Nat := columnHints% 52 7 44
private theorem check2_0 : sample.check ((7,44),8832) entries=true := by
  apply check_from_cache sample ((7,44),8832) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 52 7 45
private theorem check2_1 : sample.check ((7,45),8717) entries=true := by
  apply check_from_cache sample ((7,45),8717) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_2 : sample.check ((8,35),8606) entries=true := by decide +kernel
private def cols2_3 : List Nat := columnHints% 52 8 36
private theorem check2_3 : sample.check ((8,36),8763) entries=true := by
  apply check_from_cache sample ((8,36),8763) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 52 8 37
private theorem check2_4 : sample.check ((8,37),8876) entries=true := by
  apply check_from_cache sample ((8,37),8876) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 52 8 38
private theorem check2_5 : sample.check ((8,38),8981) entries=true := by
  apply check_from_cache sample ((8,38),8981) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 52 8 39
private theorem check2_6 : sample.check ((8,39),9040) entries=true := by
  apply check_from_cache sample ((8,39),9040) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 52 8 40
private theorem check2_7 : sample.check ((8,40),9088) entries=true := by
  apply check_from_cache sample ((8,40),9088) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 52 8 41
private theorem check2_8 : sample.check ((8,41),9088) entries=true := by
  apply check_from_cache sample ((8,41),9088) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 52 8 42
private theorem check2_9 : sample.check ((8,42),9074) entries=true := by
  apply check_from_cache sample ((8,42),9074) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 52 8 43
private theorem check2_10 : sample.check ((8,43),9010) entries=true := by
  apply check_from_cache sample ((8,43),9010) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 52 8 44
private theorem check2_11 : sample.check ((8,44),8929) entries=true := by
  apply check_from_cache sample ((8,44),8929) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,44),8832) entries && (sample.check ((7,45),8717) entries && (sample.check ((8,35),8606) entries && (sample.check ((8,36),8763) entries && (sample.check ((8,37),8876) entries && (sample.check ((8,38),8981) entries && (sample.check ((8,39),9040) entries && (sample.check ((8,40),9088) entries && (sample.check ((8,41),9088) entries && (sample.check ((8,42),9074) entries && (sample.check ((8,43),9010) entries && (sample.check ((8,44),8929) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N52
