import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols2_0 : List Nat := columnHints% 43 2 38
private theorem check2_0 : sample.check ((2,38),4333) entries=true := by
  apply check_from_cache sample ((2,38),4333) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 43 2 39
private theorem check2_1 : sample.check ((2,39),4206) entries=true := by
  apply check_from_cache sample ((2,39),4206) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 43 3 26
private theorem check2_2 : sample.check ((3,26),4136) entries=true := by
  apply check_from_cache sample ((3,26),4136) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 43 3 27
private theorem check2_3 : sample.check ((3,27),4277) entries=true := by
  apply check_from_cache sample ((3,27),4277) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 43 3 28
private theorem check2_4 : sample.check ((3,28),4388) entries=true := by
  apply check_from_cache sample ((3,28),4388) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 43 3 29
private theorem check2_5 : sample.check ((3,29),4498) entries=true := by
  apply check_from_cache sample ((3,29),4498) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 43 3 30
private theorem check2_6 : sample.check ((3,30),4576) entries=true := by
  apply check_from_cache sample ((3,30),4576) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 43 3 31
private theorem check2_7 : sample.check ((3,31),4650) entries=true := by
  apply check_from_cache sample ((3,31),4650) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 43 3 32
private theorem check2_8 : sample.check ((3,32),4690) entries=true := by
  apply check_from_cache sample ((3,32),4690) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 43 3 33
private theorem check2_9 : sample.check ((3,33),4723) entries=true := by
  apply check_from_cache sample ((3,33),4723) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 43 3 34
private theorem check2_10 : sample.check ((3,34),4720) entries=true := by
  apply check_from_cache sample ((3,34),4720) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 43 3 35
private theorem check2_11 : sample.check ((3,35),4707) entries=true := by
  apply check_from_cache sample ((3,35),4707) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,38),4333) entries && (sample.check ((2,39),4206) entries && (sample.check ((3,26),4136) entries && (sample.check ((3,27),4277) entries && (sample.check ((3,28),4388) entries && (sample.check ((3,29),4498) entries && (sample.check ((3,30),4576) entries && (sample.check ((3,31),4650) entries && (sample.check ((3,32),4690) entries && (sample.check ((3,33),4723) entries && (sample.check ((3,34),4720) entries && (sample.check ((3,35),4707) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N43
