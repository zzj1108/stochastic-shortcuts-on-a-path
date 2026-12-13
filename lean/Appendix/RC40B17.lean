import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols17_0 : List Nat := columnHints% 40 11 30
private theorem check17_0 : sample.check ((11,30),3912) entries=true := by
  apply check_from_cache sample ((11,30),3912) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 40 11 31
private theorem check17_1 : sample.check ((11,31),3957) entries=true := by
  apply check_from_cache sample ((11,31),3957) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 40 11 32
private theorem check17_2 : sample.check ((11,32),3960) entries=true := by
  apply check_from_cache sample ((11,32),3960) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 40 11 33
private theorem check17_3 : sample.check ((11,33),3949) entries=true := by
  apply check_from_cache sample ((11,33),3949) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 40 11 34
private theorem check17_4 : sample.check ((11,34),3894) entries=true := by
  apply check_from_cache sample ((11,34),3894) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 40 11 35
private theorem check17_5 : sample.check ((11,35),3822) entries=true := by
  apply check_from_cache sample ((11,35),3822) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 40 11 36
private theorem check17_6 : sample.check ((11,36),3704) entries=true := by
  apply check_from_cache sample ((11,36),3704) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 40 11 37
private theorem check17_7 : sample.check ((11,37),3566) entries=true := by
  apply check_from_cache sample ((11,37),3566) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 40 11 38
private theorem check17_8 : sample.check ((11,38),3380) entries=true := by
  apply check_from_cache sample ((11,38),3380) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 40 11 39
private theorem check17_9 : sample.check ((11,39),3171) entries=true := by
  apply check_from_cache sample ((11,39),3171) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_10 : sample.check ((12,24),3043) entries=true := by decide +kernel
private def cols17_11 : List Nat := columnHints% 40 12 25
private theorem check17_11 : sample.check ((12,25),3220) entries=true := by
  apply check_from_cache sample ((12,25),3220) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,30),3912) entries && (sample.check ((11,31),3957) entries && (sample.check ((11,32),3960) entries && (sample.check ((11,33),3949) entries && (sample.check ((11,34),3894) entries && (sample.check ((11,35),3822) entries && (sample.check ((11,36),3704) entries && (sample.check ((11,37),3566) entries && (sample.check ((11,38),3380) entries && (sample.check ((11,39),3171) entries && (sample.check ((12,24),3043) entries && (sample.check ((12,25),3220) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N40
