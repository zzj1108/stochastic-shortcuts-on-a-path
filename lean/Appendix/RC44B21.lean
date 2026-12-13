import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private theorem check21_0 : sample.check ((13,43),4165) entries=true := by decide +kernel
private theorem check21_1 : sample.check ((14,28),4291) entries=true := by decide +kernel
private def cols21_2 : List Nat := columnHints% 44 14 29
private theorem check21_2 : sample.check ((14,29),4480) entries=true := by
  apply check_from_cache sample ((14,29),4480) cols21_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_3 : List Nat := columnHints% 44 14 30
private theorem check21_3 : sample.check ((14,30),4662) entries=true := by
  apply check_from_cache sample ((14,30),4662) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 44 14 31
private theorem check21_4 : sample.check ((14,31),4800) entries=true := by
  apply check_from_cache sample ((14,31),4800) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 44 14 32
private theorem check21_5 : sample.check ((14,32),4928) entries=true := by
  apply check_from_cache sample ((14,32),4928) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 44 14 33
private theorem check21_6 : sample.check ((14,33),5010) entries=true := by
  apply check_from_cache sample ((14,33),5010) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 44 14 34
private theorem check21_7 : sample.check ((14,34),5079) entries=true := by
  apply check_from_cache sample ((14,34),5079) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_8 : List Nat := columnHints% 44 14 35
private theorem check21_8 : sample.check ((14,35),5100) entries=true := by
  apply check_from_cache sample ((14,35),5100) cols21_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_9 : List Nat := columnHints% 44 14 36
private theorem check21_9 : sample.check ((14,36),5105) entries=true := by
  apply check_from_cache sample ((14,36),5105) cols21_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_10 : List Nat := columnHints% 44 14 37
private theorem check21_10 : sample.check ((14,37),5060) entries=true := by
  apply check_from_cache sample ((14,37),5060) cols21_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_11 : List Nat := columnHints% 44 14 38
private theorem check21_11 : sample.check ((14,38),4996) entries=true := by
  apply check_from_cache sample ((14,38),4996) cols21_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,43),4165) entries && (sample.check ((14,28),4291) entries && (sample.check ((14,29),4480) entries && (sample.check ((14,30),4662) entries && (sample.check ((14,31),4800) entries && (sample.check ((14,32),4928) entries && (sample.check ((14,33),5010) entries && (sample.check ((14,34),5079) entries && (sample.check ((14,35),5100) entries && (sample.check ((14,36),5105) entries && (sample.check ((14,37),5060) entries && (sample.check ((14,38),4996) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N44
