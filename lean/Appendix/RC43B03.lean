import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols3_0 : List Nat := columnHints% 43 3 36
private theorem check3_0 : sample.check ((3,36),4656) entries=true := by
  apply check_from_cache sample ((3,36),4656) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 43 3 37
private theorem check3_1 : sample.check ((3,37),4592) entries=true := by
  apply check_from_cache sample ((3,37),4592) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 43 3 38
private theorem check3_2 : sample.check ((3,38),4488) entries=true := by
  apply check_from_cache sample ((3,38),4488) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 43 3 39
private theorem check3_3 : sample.check ((3,39),4368) entries=true := by
  apply check_from_cache sample ((3,39),4368) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 43 3 40
private theorem check3_4 : sample.check ((3,40),4206) entries=true := by
  apply check_from_cache sample ((3,40),4206) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 43 4 25
private theorem check3_5 : sample.check ((4,25),4110) entries=true := by
  apply check_from_cache sample ((4,25),4110) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 43 4 26
private theorem check3_6 : sample.check ((4,26),4270) entries=true := by
  apply check_from_cache sample ((4,26),4270) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 43 4 27
private theorem check3_7 : sample.check ((4,27),4400) entries=true := by
  apply check_from_cache sample ((4,27),4400) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 43 4 28
private theorem check3_8 : sample.check ((4,28),4530) entries=true := by
  apply check_from_cache sample ((4,28),4530) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 43 4 29
private theorem check3_9 : sample.check ((4,29),4628) entries=true := by
  apply check_from_cache sample ((4,29),4628) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 43 4 30
private theorem check3_10 : sample.check ((4,30),4723) entries=true := by
  apply check_from_cache sample ((4,30),4723) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 43 4 31
private theorem check3_11 : sample.check ((4,31),4784) entries=true := by
  apply check_from_cache sample ((4,31),4784) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,36),4656) entries && (sample.check ((3,37),4592) entries && (sample.check ((3,38),4488) entries && (sample.check ((3,39),4368) entries && (sample.check ((3,40),4206) entries && (sample.check ((4,25),4110) entries && (sample.check ((4,26),4270) entries && (sample.check ((4,27),4400) entries && (sample.check ((4,28),4530) entries && (sample.check ((4,29),4628) entries && (sample.check ((4,30),4723) entries && (sample.check ((4,31),4784) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N43
