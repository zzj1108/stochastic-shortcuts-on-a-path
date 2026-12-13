import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols2_0 : List Nat := columnHints% 53 4 36
private theorem check2_0 : sample.check ((4,36),8600) entries=true := by
  apply check_from_cache sample ((4,36),8600) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 53 4 37
private theorem check2_1 : sample.check ((4,37),8720) entries=true := by
  apply check_from_cache sample ((4,37),8720) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 53 4 38
private theorem check2_2 : sample.check ((4,38),8835) entries=true := by
  apply check_from_cache sample ((4,38),8835) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 53 4 39
private theorem check2_3 : sample.check ((4,39),8908) entries=true := by
  apply check_from_cache sample ((4,39),8908) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 53 4 40
private theorem check2_4 : sample.check ((4,40),8973) entries=true := by
  apply check_from_cache sample ((4,40),8973) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 53 4 41
private theorem check2_5 : sample.check ((4,41),8994) entries=true := by
  apply check_from_cache sample ((4,41),8994) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 53 4 42
private theorem check2_6 : sample.check ((4,42),9004) entries=true := by
  apply check_from_cache sample ((4,42),9004) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 53 4 43
private theorem check2_7 : sample.check ((4,43),8968) entries=true := by
  apply check_from_cache sample ((4,43),8968) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 53 4 44
private theorem check2_8 : sample.check ((4,44),8918) entries=true := by
  apply check_from_cache sample ((4,44),8918) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 53 4 45
private theorem check2_9 : sample.check ((4,45),8820) entries=true := by
  apply check_from_cache sample ((4,45),8820) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 53 4 46
private theorem check2_10 : sample.check ((4,46),8705) entries=true := by
  apply check_from_cache sample ((4,46),8705) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 53 4 47
private theorem check2_11 : sample.check ((4,47),8540) entries=true := by
  apply check_from_cache sample ((4,47),8540) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,36),8600) entries && (sample.check ((4,37),8720) entries && (sample.check ((4,38),8835) entries && (sample.check ((4,39),8908) entries && (sample.check ((4,40),8973) entries && (sample.check ((4,41),8994) entries && (sample.check ((4,42),9004) entries && (sample.check ((4,43),8968) entries && (sample.check ((4,44),8918) entries && (sample.check ((4,45),8820) entries && (sample.check ((4,46),8705) entries && (sample.check ((4,47),8540) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N53
