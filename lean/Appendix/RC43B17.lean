import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols17_0 : List Nat := columnHints% 43 13 39
private theorem check17_0 : sample.check ((13,39),4498) entries=true := by
  apply check_from_cache sample ((13,39),4498) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_1 : sample.check ((13,40),4316) entries=true := by decide +kernel
private theorem check17_2 : sample.check ((13,41),4110) entries=true := by decide +kernel
private theorem check17_3 : sample.check ((14,29),4228) entries=true := by decide +kernel
private theorem check17_4 : sample.check ((14,30),4388) entries=true := by decide +kernel
private def cols17_5 : List Nat := columnHints% 43 14 31
private theorem check17_5 : sample.check ((14,31),4504) entries=true := by
  apply check_from_cache sample ((14,31),4504) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 43 14 32
private theorem check17_6 : sample.check ((14,32),4609) entries=true := by
  apply check_from_cache sample ((14,32),4609) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 43 14 33
private theorem check17_7 : sample.check ((14,33),4668) entries=true := by
  apply check_from_cache sample ((14,33),4668) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 43 14 34
private theorem check17_8 : sample.check ((14,34),4713) entries=true := by
  apply check_from_cache sample ((14,34),4713) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 43 14 35
private theorem check17_9 : sample.check ((14,35),4710) entries=true := by
  apply check_from_cache sample ((14,35),4710) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 43 14 36
private theorem check17_10 : sample.check ((14,36),4690) entries=true := by
  apply check_from_cache sample ((14,36),4690) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 43 14 37
private theorem check17_11 : sample.check ((14,37),4620) entries=true := by
  apply check_from_cache sample ((14,37),4620) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,39),4498) entries && (sample.check ((13,40),4316) entries && (sample.check ((13,41),4110) entries && (sample.check ((14,29),4228) entries && (sample.check ((14,30),4388) entries && (sample.check ((14,31),4504) entries && (sample.check ((14,32),4609) entries && (sample.check ((14,33),4668) entries && (sample.check ((14,34),4713) entries && (sample.check ((14,35),4710) entries && (sample.check ((14,36),4690) entries && (sample.check ((14,37),4620) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N43
