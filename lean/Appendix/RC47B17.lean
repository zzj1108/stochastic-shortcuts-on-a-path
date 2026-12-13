import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols17_0 : List Nat := columnHints% 47 13 43
private theorem check17_0 : sample.check ((13,43),5971) entries=true := by
  apply check_from_cache sample ((13,43),5971) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_1 : sample.check ((13,44),5740) entries=true := by decide +kernel
private theorem check17_2 : sample.check ((14,31),5688) entries=true := by decide +kernel
private def cols17_3 : List Nat := columnHints% 47 14 32
private theorem check17_3 : sample.check ((14,32),5885) entries=true := by
  apply check_from_cache sample ((14,32),5885) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 47 14 33
private theorem check17_4 : sample.check ((14,33),6036) entries=true := by
  apply check_from_cache sample ((14,33),6036) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 47 14 34
private theorem check17_5 : sample.check ((14,34),6177) entries=true := by
  apply check_from_cache sample ((14,34),6177) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 47 14 35
private theorem check17_6 : sample.check ((14,35),6270) entries=true := by
  apply check_from_cache sample ((14,35),6270) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 47 14 36
private theorem check17_7 : sample.check ((14,36),6350) entries=true := by
  apply check_from_cache sample ((14,36),6350) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 47 14 37
private theorem check17_8 : sample.check ((14,37),6380) entries=true := by
  apply check_from_cache sample ((14,37),6380) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 47 14 38
private theorem check17_9 : sample.check ((14,38),6394) entries=true := by
  apply check_from_cache sample ((14,38),6394) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 47 14 39
private theorem check17_10 : sample.check ((14,39),6356) entries=true := by
  apply check_from_cache sample ((14,39),6356) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 47 14 40
private theorem check17_11 : sample.check ((14,40),6299) entries=true := by
  apply check_from_cache sample ((14,40),6299) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,43),5971) entries && (sample.check ((13,44),5740) entries && (sample.check ((14,31),5688) entries && (sample.check ((14,32),5885) entries && (sample.check ((14,33),6036) entries && (sample.check ((14,34),6177) entries && (sample.check ((14,35),6270) entries && (sample.check ((14,36),6350) entries && (sample.check ((14,37),6380) entries && (sample.check ((14,38),6394) entries && (sample.check ((14,39),6356) entries && (sample.check ((14,40),6299) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N47
