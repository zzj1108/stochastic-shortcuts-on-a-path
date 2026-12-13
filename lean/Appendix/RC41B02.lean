import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols2_0 : List Nat := columnHints% 41 2 35
private theorem check2_0 : sample.check ((2,35),3856) entries=true := by
  apply check_from_cache sample ((2,35),3856) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 41 2 36
private theorem check2_1 : sample.check ((2,36),3783) entries=true := by
  apply check_from_cache sample ((2,36),3783) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 41 2 37
private theorem check2_2 : sample.check ((2,37),3672) entries=true := by
  apply check_from_cache sample ((2,37),3672) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 41 2 38
private theorem check2_3 : sample.check ((2,38),3545) entries=true := by
  apply check_from_cache sample ((2,38),3545) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 41 3 25
private theorem check2_4 : sample.check ((3,25),3629) entries=true := by
  apply check_from_cache sample ((3,25),3629) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 41 3 26
private theorem check2_5 : sample.check ((3,26),3740) entries=true := by
  apply check_from_cache sample ((3,26),3740) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 41 3 27
private theorem check2_6 : sample.check ((3,27),3851) entries=true := by
  apply check_from_cache sample ((3,27),3851) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 41 3 28
private theorem check2_7 : sample.check ((3,28),3932) entries=true := by
  apply check_from_cache sample ((3,28),3932) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 41 3 29
private theorem check2_8 : sample.check ((3,29),4010) entries=true := by
  apply check_from_cache sample ((3,29),4010) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 41 3 30
private theorem check2_9 : sample.check ((3,30),4056) entries=true := by
  apply check_from_cache sample ((3,30),4056) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 41 3 31
private theorem check2_10 : sample.check ((3,31),4096) entries=true := by
  apply check_from_cache sample ((3,31),4096) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 41 3 32
private theorem check2_11 : sample.check ((3,32),4102) entries=true := by
  apply check_from_cache sample ((3,32),4102) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,35),3856) entries && (sample.check ((2,36),3783) entries && (sample.check ((2,37),3672) entries && (sample.check ((2,38),3545) entries && (sample.check ((3,25),3629) entries && (sample.check ((3,26),3740) entries && (sample.check ((3,27),3851) entries && (sample.check ((3,28),3932) entries && (sample.check ((3,29),4010) entries && (sample.check ((3,30),4056) entries && (sample.check ((3,31),4096) entries && (sample.check ((3,32),4102) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N41
