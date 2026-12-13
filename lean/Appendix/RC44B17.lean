import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols17_0 : List Nat := columnHints% 44 11 30
private theorem check17_0 : sample.check ((11,30),5064) entries=true := by
  apply check_from_cache sample ((11,30),5064) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 44 11 31
private theorem check17_1 : sample.check ((11,31),5193) entries=true := by
  apply check_from_cache sample ((11,31),5193) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 44 11 32
private theorem check17_2 : sample.check ((11,32),5280) entries=true := by
  apply check_from_cache sample ((11,32),5280) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 44 11 33
private theorem check17_3 : sample.check ((11,33),5357) entries=true := by
  apply check_from_cache sample ((11,33),5357) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 44 11 34
private theorem check17_4 : sample.check ((11,34),5390) entries=true := by
  apply check_from_cache sample ((11,34),5390) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 44 11 35
private theorem check17_5 : sample.check ((11,35),5410) entries=true := by
  apply check_from_cache sample ((11,35),5410) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 44 11 36
private theorem check17_6 : sample.check ((11,36),5384) entries=true := by
  apply check_from_cache sample ((11,36),5384) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 44 11 37
private theorem check17_7 : sample.check ((11,37),5342) entries=true := by
  apply check_from_cache sample ((11,37),5342) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 44 11 38
private theorem check17_8 : sample.check ((11,38),5252) entries=true := by
  apply check_from_cache sample ((11,38),5252) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 44 11 39
private theorem check17_9 : sample.check ((11,39),5143) entries=true := by
  apply check_from_cache sample ((11,39),5143) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 44 11 40
private theorem check17_10 : sample.check ((11,40),4984) entries=true := by
  apply check_from_cache sample ((11,40),4984) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 44 11 41
private theorem check17_11 : sample.check ((11,41),4803) entries=true := by
  apply check_from_cache sample ((11,41),4803) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,30),5064) entries && (sample.check ((11,31),5193) entries && (sample.check ((11,32),5280) entries && (sample.check ((11,33),5357) entries && (sample.check ((11,34),5390) entries && (sample.check ((11,35),5410) entries && (sample.check ((11,36),5384) entries && (sample.check ((11,37),5342) entries && (sample.check ((11,38),5252) entries && (sample.check ((11,39),5143) entries && (sample.check ((11,40),4984) entries && (sample.check ((11,41),4803) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N44
