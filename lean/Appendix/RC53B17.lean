import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private theorem check17_0 : sample.check ((14,34),8373) entries=true := by decide +kernel
private def cols17_1 : List Nat := columnHints% 53 14 35
private theorem check17_1 : sample.check ((14,35),8610) entries=true := by
  apply check_from_cache sample ((14,35),8610) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 53 14 36
private theorem check17_2 : sample.check ((14,36),8840) entries=true := by
  apply check_from_cache sample ((14,36),8840) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 53 14 37
private theorem check17_3 : sample.check ((14,37),9020) entries=true := by
  apply check_from_cache sample ((14,37),9020) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 53 14 38
private theorem check17_4 : sample.check ((14,38),9190) entries=true := by
  apply check_from_cache sample ((14,38),9190) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 53 14 39
private theorem check17_5 : sample.check ((14,39),9308) entries=true := by
  apply check_from_cache sample ((14,39),9308) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 53 14 40
private theorem check17_6 : sample.check ((14,40),9413) entries=true := by
  apply check_from_cache sample ((14,40),9413) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 53 14 41
private theorem check17_7 : sample.check ((14,41),9464) entries=true := by
  apply check_from_cache sample ((14,41),9464) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 53 14 42
private theorem check17_8 : sample.check ((14,42),9499) entries=true := by
  apply check_from_cache sample ((14,42),9499) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 53 14 43
private theorem check17_9 : sample.check ((14,43),9478) entries=true := by
  apply check_from_cache sample ((14,43),9478) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 53 14 44
private theorem check17_10 : sample.check ((14,44),9438) entries=true := by
  apply check_from_cache sample ((14,44),9438) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 53 14 45
private theorem check17_11 : sample.check ((14,45),9340) entries=true := by
  apply check_from_cache sample ((14,45),9340) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,34),8373) entries && (sample.check ((14,35),8610) entries && (sample.check ((14,36),8840) entries && (sample.check ((14,37),9020) entries && (sample.check ((14,38),9190) entries && (sample.check ((14,39),9308) entries && (sample.check ((14,40),9413) entries && (sample.check ((14,41),9464) entries && (sample.check ((14,42),9499) entries && (sample.check ((14,43),9478) entries && (sample.check ((14,44),9438) entries && (sample.check ((14,45),9340) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N53
