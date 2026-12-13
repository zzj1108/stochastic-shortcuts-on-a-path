import Appendix.RC42Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
private def cols2_0 : List Nat := columnHints% 42 7 29
private theorem check2_0 : sample.check ((7,29),4569) entries=true := by
  apply check_from_cache sample ((7,29),4569) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 42 7 30
private theorem check2_1 : sample.check ((7,30),4642) entries=true := by
  apply check_from_cache sample ((7,30),4642) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 42 7 31
private theorem check2_2 : sample.check ((7,31),4708) entries=true := by
  apply check_from_cache sample ((7,31),4708) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 42 7 32
private theorem check2_3 : sample.check ((7,32),4736) entries=true := by
  apply check_from_cache sample ((7,32),4736) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 42 7 33
private theorem check2_4 : sample.check ((7,33),4754) entries=true := by
  apply check_from_cache sample ((7,33),4754) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 42 7 34
private theorem check2_5 : sample.check ((7,34),4732) entries=true := by
  apply check_from_cache sample ((7,34),4732) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 42 7 35
private theorem check2_6 : sample.check ((7,35),4697) entries=true := by
  apply check_from_cache sample ((7,35),4697) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 42 7 36
private theorem check2_7 : sample.check ((7,36),4620) entries=true := by
  apply check_from_cache sample ((7,36),4620) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_8 : sample.check ((7,37),4527) entries=true := by decide +kernel
private theorem check2_9 : sample.check ((8,28),4461) entries=true := by decide +kernel
private theorem check2_10 : sample.check ((8,29),4560) entries=true := by decide +kernel
private def cols2_11 : List Nat := columnHints% 42 8 30
private theorem check2_11 : sample.check ((8,30),4653) entries=true := by
  apply check_from_cache sample ((8,30),4653) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,29),4569) entries && (sample.check ((7,30),4642) entries && (sample.check ((7,31),4708) entries && (sample.check ((7,32),4736) entries && (sample.check ((7,33),4754) entries && (sample.check ((7,34),4732) entries && (sample.check ((7,35),4697) entries && (sample.check ((7,36),4620) entries && (sample.check ((7,37),4527) entries && (sample.check ((8,28),4461) entries && (sample.check ((8,29),4560) entries && (sample.check ((8,30),4653) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N42
