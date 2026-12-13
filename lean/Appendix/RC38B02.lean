import Appendix.RC38Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N38
open Cert
private theorem check2_0 : sample.check ((7,26),3336) entries=true := by decide +kernel
private def cols2_1 : List Nat := columnHints% 38 7 27
private theorem check2_1 : sample.check ((7,27),3415) entries=true := by
  apply check_from_cache sample ((7,27),3415) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 38 7 28
private theorem check2_2 : sample.check ((7,28),3460) entries=true := by
  apply check_from_cache sample ((7,28),3460) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 38 7 29
private theorem check2_3 : sample.check ((7,29),3497) entries=true := by
  apply check_from_cache sample ((7,29),3497) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 38 7 30
private theorem check2_4 : sample.check ((7,30),3498) entries=true := by
  apply check_from_cache sample ((7,30),3498) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 38 7 31
private theorem check2_5 : sample.check ((7,31),3488) entries=true := by
  apply check_from_cache sample ((7,31),3488) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 38 7 32
private theorem check2_6 : sample.check ((7,32),3440) entries=true := by
  apply check_from_cache sample ((7,32),3440) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 38 7 33
private theorem check2_7 : sample.check ((7,33),3378) entries=true := by
  apply check_from_cache sample ((7,33),3378) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_8 : sample.check ((7,34),3276) entries=true := by decide +kernel
private def cols2_9 : List Nat := columnHints% 38 8 26
private theorem check2_9 : sample.check ((8,26),3320) entries=true := by
  apply check_from_cache sample ((8,26),3320) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 38 8 27
private theorem check2_10 : sample.check ((8,27),3390) entries=true := by
  apply check_from_cache sample ((8,27),3390) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 38 8 28
private theorem check2_11 : sample.check ((8,28),3453) entries=true := by
  apply check_from_cache sample ((8,28),3453) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,26),3336) entries && (sample.check ((7,27),3415) entries && (sample.check ((7,28),3460) entries && (sample.check ((7,29),3497) entries && (sample.check ((7,30),3498) entries && (sample.check ((7,31),3488) entries && (sample.check ((7,32),3440) entries && (sample.check ((7,33),3378) entries && (sample.check ((7,34),3276) entries && (sample.check ((8,26),3320) entries && (sample.check ((8,27),3390) entries && (sample.check ((8,28),3453) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N38
