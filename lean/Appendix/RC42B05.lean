import Appendix.RC42Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
private theorem check5_0 : sample.check ((10,37),4498) entries=true := by decide +kernel
private theorem check5_1 : sample.check ((11,30),4488) entries=true := by decide +kernel
private def cols5_2 : List Nat := columnHints% 42 11 31
private theorem check5_2 : sample.check ((11,31),4575) entries=true := by
  apply check_from_cache sample ((11,31),4575) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 42 11 32
private theorem check5_3 : sample.check ((11,32),4620) entries=true := by
  apply check_from_cache sample ((11,32),4620) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 42 11 33
private theorem check5_4 : sample.check ((11,33),4653) entries=true := by
  apply check_from_cache sample ((11,33),4653) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 42 11 34
private theorem check5_5 : sample.check ((11,34),4642) entries=true := by
  apply check_from_cache sample ((11,34),4642) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_6 : sample.check ((11,35),4616) entries=true := by decide +kernel
private theorem check5_7 : sample.check ((11,36),4544) entries=true := by decide +kernel
private theorem check5_8 : sample.check ((11,37),4454) entries=true := by decide +kernel
private theorem check5_9 : sample.check ((12,31),4470) entries=true := by decide +kernel
private theorem check5_10 : sample.check ((12,32),4537) entries=true := by decide +kernel
private theorem check5_11 : sample.check ((12,33),4560) entries=true := by decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,37),4498) entries && (sample.check ((11,30),4488) entries && (sample.check ((11,31),4575) entries && (sample.check ((11,32),4620) entries && (sample.check ((11,33),4653) entries && (sample.check ((11,34),4642) entries && (sample.check ((11,35),4616) entries && (sample.check ((11,36),4544) entries && (sample.check ((11,37),4454) entries && (sample.check ((12,31),4470) entries && (sample.check ((12,32),4537) entries && (sample.check ((12,33),4560) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N42
