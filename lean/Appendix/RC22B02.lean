import Appendix.RC22Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
private def cols2_0 : List Nat := columnHints% 22 2 21
private theorem check2_0 : sample.check ((2,21),510) entries=true := by
  apply check_from_cache sample ((2,21),510) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 22 3 12
private theorem check2_1 : sample.check ((3,12),496) entries=true := by
  apply check_from_cache sample ((3,12),496) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 22 3 13
private theorem check2_2 : sample.check ((3,13),546) entries=true := by
  apply check_from_cache sample ((3,13),546) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 22 3 14
private theorem check2_3 : sample.check ((3,14),580) entries=true := by
  apply check_from_cache sample ((3,14),580) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 22 3 15
private theorem check2_4 : sample.check ((3,15),613) entries=true := by
  apply check_from_cache sample ((3,15),613) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 22 3 16
private theorem check2_5 : sample.check ((3,16),628) entries=true := by
  apply check_from_cache sample ((3,16),628) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 22 3 17
private theorem check2_6 : sample.check ((3,17),639) entries=true := by
  apply check_from_cache sample ((3,17),639) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 22 3 18
private theorem check2_7 : sample.check ((3,18),630) entries=true := by
  apply check_from_cache sample ((3,18),630) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 22 3 19
private theorem check2_8 : sample.check ((3,19),614) entries=true := by
  apply check_from_cache sample ((3,19),614) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 22 3 20
private theorem check2_9 : sample.check ((3,20),576) entries=true := by
  apply check_from_cache sample ((3,20),576) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 22 3 21
private theorem check2_10 : sample.check ((3,21),528) entries=true := by
  apply check_from_cache sample ((3,21),528) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 22 4 12
private theorem check2_11 : sample.check ((4,12),490) entries=true := by
  apply check_from_cache sample ((4,12),490) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,21),510) entries && (sample.check ((3,12),496) entries && (sample.check ((3,13),546) entries && (sample.check ((3,14),580) entries && (sample.check ((3,15),613) entries && (sample.check ((3,16),628) entries && (sample.check ((3,17),639) entries && (sample.check ((3,18),630) entries && (sample.check ((3,19),614) entries && (sample.check ((3,20),576) entries && (sample.check ((3,21),528) entries && (sample.check ((4,12),490) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N22
