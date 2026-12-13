import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private theorem check16_0 : sample.check ((13,28),3752) entries=true := by decide +kernel
private def cols16_1 : List Nat := columnHints% 41 13 29
private theorem check16_1 : sample.check ((13,29),3885) entries=true := by
  apply check_from_cache sample ((13,29),3885) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 41 13 30
private theorem check16_2 : sample.check ((13,30),3976) entries=true := by
  apply check_from_cache sample ((13,30),3976) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 41 13 31
private theorem check16_3 : sample.check ((13,31),4056) entries=true := by
  apply check_from_cache sample ((13,31),4056) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 41 13 32
private theorem check16_4 : sample.check ((13,32),4092) entries=true := by
  apply check_from_cache sample ((13,32),4092) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 41 13 33
private theorem check16_5 : sample.check ((13,33),4114) entries=true := by
  apply check_from_cache sample ((13,33),4114) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 41 13 34
private theorem check16_6 : sample.check ((13,34),4090) entries=true := by
  apply check_from_cache sample ((13,34),4090) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 41 13 35
private theorem check16_7 : sample.check ((13,35),4049) entries=true := by
  apply check_from_cache sample ((13,35),4049) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 41 13 36
private theorem check16_8 : sample.check ((13,36),3960) entries=true := by
  apply check_from_cache sample ((13,36),3960) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_9 : sample.check ((13,37),3851) entries=true := by decide +kernel
private theorem check16_10 : sample.check ((13,38),3692) entries=true := by decide +kernel
private theorem check16_11 : sample.check ((13,39),3510) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,28),3752) entries && (sample.check ((13,29),3885) entries && (sample.check ((13,30),3976) entries && (sample.check ((13,31),4056) entries && (sample.check ((13,32),4092) entries && (sample.check ((13,33),4114) entries && (sample.check ((13,34),4090) entries && (sample.check ((13,35),4049) entries && (sample.check ((13,36),3960) entries && (sample.check ((13,37),3851) entries && (sample.check ((13,38),3692) entries && (sample.check ((13,39),3510) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N41
