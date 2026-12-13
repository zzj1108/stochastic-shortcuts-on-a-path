import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols2_0 : List Nat := columnHints% 44 1 41
private theorem check2_0 : sample.check ((1,41),4148) entries=true := by
  apply check_from_cache sample ((1,41),4148) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 44 2 26
private theorem check2_1 : sample.check ((2,26),4168) entries=true := by
  apply check_from_cache sample ((2,26),4168) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 44 2 27
private theorem check2_2 : sample.check ((2,27),4304) entries=true := by
  apply check_from_cache sample ((2,27),4304) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 44 2 28
private theorem check2_3 : sample.check ((2,28),4442) entries=true := by
  apply check_from_cache sample ((2,28),4442) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 44 2 29
private theorem check2_4 : sample.check ((2,29),4550) entries=true := by
  apply check_from_cache sample ((2,29),4550) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 44 2 30
private theorem check2_5 : sample.check ((2,30),4657) entries=true := by
  apply check_from_cache sample ((2,30),4657) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 44 2 31
private theorem check2_6 : sample.check ((2,31),4732) entries=true := by
  apply check_from_cache sample ((2,31),4732) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 44 2 32
private theorem check2_7 : sample.check ((2,32),4803) entries=true := by
  apply check_from_cache sample ((2,32),4803) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 44 2 33
private theorem check2_8 : sample.check ((2,33),4840) entries=true := by
  apply check_from_cache sample ((2,33),4840) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 44 2 34
private theorem check2_9 : sample.check ((2,34),4870) entries=true := by
  apply check_from_cache sample ((2,34),4870) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 44 2 35
private theorem check2_10 : sample.check ((2,35),4864) entries=true := by
  apply check_from_cache sample ((2,35),4864) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 44 2 36
private theorem check2_11 : sample.check ((2,36),4848) entries=true := by
  apply check_from_cache sample ((2,36),4848) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,41),4148) entries && (sample.check ((2,26),4168) entries && (sample.check ((2,27),4304) entries && (sample.check ((2,28),4442) entries && (sample.check ((2,29),4550) entries && (sample.check ((2,30),4657) entries && (sample.check ((2,31),4732) entries && (sample.check ((2,32),4803) entries && (sample.check ((2,33),4840) entries && (sample.check ((2,34),4870) entries && (sample.check ((2,35),4864) entries && (sample.check ((2,36),4848) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N44
