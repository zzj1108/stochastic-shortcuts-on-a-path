import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols2_0 : List Nat := columnHints% 51 4 34
private theorem check2_0 : sample.check ((4,34),7596) entries=true := by
  apply check_from_cache sample ((4,34),7596) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 51 4 35
private theorem check2_1 : sample.check ((4,35),7720) entries=true := by
  apply check_from_cache sample ((4,35),7720) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 51 4 36
private theorem check2_2 : sample.check ((4,36),7840) entries=true := by
  apply check_from_cache sample ((4,36),7840) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 51 4 37
private theorem check2_3 : sample.check ((4,37),7920) entries=true := by
  apply check_from_cache sample ((4,37),7920) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 51 4 38
private theorem check2_4 : sample.check ((4,38),7993) entries=true := by
  apply check_from_cache sample ((4,38),7993) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 51 4 39
private theorem check2_5 : sample.check ((4,39),8024) entries=true := by
  apply check_from_cache sample ((4,39),8024) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 51 4 40
private theorem check2_6 : sample.check ((4,40),8045) entries=true := by
  apply check_from_cache sample ((4,40),8045) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 51 4 41
private theorem check2_7 : sample.check ((4,41),8022) entries=true := by
  apply check_from_cache sample ((4,41),8022) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 51 4 42
private theorem check2_8 : sample.check ((4,42),7986) entries=true := by
  apply check_from_cache sample ((4,42),7986) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 51 4 43
private theorem check2_9 : sample.check ((4,43),7904) entries=true := by
  apply check_from_cache sample ((4,43),7904) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 51 4 44
private theorem check2_10 : sample.check ((4,44),7806) entries=true := by
  apply check_from_cache sample ((4,44),7806) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 51 4 45
private theorem check2_11 : sample.check ((4,45),7660) entries=true := by
  apply check_from_cache sample ((4,45),7660) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,34),7596) entries && (sample.check ((4,35),7720) entries && (sample.check ((4,36),7840) entries && (sample.check ((4,37),7920) entries && (sample.check ((4,38),7993) entries && (sample.check ((4,39),8024) entries && (sample.check ((4,40),8045) entries && (sample.check ((4,41),8022) entries && (sample.check ((4,42),7986) entries && (sample.check ((4,43),7904) entries && (sample.check ((4,44),7806) entries && (sample.check ((4,45),7660) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N51
