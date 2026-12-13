import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols4_0 : List Nat := columnHints% 45 6 36
private theorem check4_0 : sample.check ((6,36),5782) entries=true := by
  apply check_from_cache sample ((6,36),5782) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 45 6 37
private theorem check4_1 : sample.check ((6,37),5740) entries=true := by
  apply check_from_cache sample ((6,37),5740) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 45 6 38
private theorem check4_2 : sample.check ((6,38),5684) entries=true := by
  apply check_from_cache sample ((6,38),5684) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 45 6 39
private theorem check4_3 : sample.check ((6,39),5584) entries=true := by
  apply check_from_cache sample ((6,39),5584) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 45 6 40
private theorem check4_4 : sample.check ((6,40),5467) entries=true := by
  apply check_from_cache sample ((6,40),5467) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 45 6 41
private theorem check4_5 : sample.check ((6,41),5304) entries=true := by
  apply check_from_cache sample ((6,41),5304) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 45 6 42
private theorem check4_6 : sample.check ((6,42),5121) entries=true := by
  apply check_from_cache sample ((6,42),5121) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 45 7 28
private theorem check4_7 : sample.check ((7,28),5210) entries=true := by
  apply check_from_cache sample ((7,28),5210) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 45 7 29
private theorem check4_8 : sample.check ((7,29),5373) entries=true := by
  apply check_from_cache sample ((7,29),5373) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 45 7 30
private theorem check4_9 : sample.check ((7,30),5500) entries=true := by
  apply check_from_cache sample ((7,30),5500) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 45 7 31
private theorem check4_10 : sample.check ((7,31),5623) entries=true := by
  apply check_from_cache sample ((7,31),5623) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 45 7 32
private theorem check4_11 : sample.check ((7,32),5708) entries=true := by
  apply check_from_cache sample ((7,32),5708) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,36),5782) entries && (sample.check ((6,37),5740) entries && (sample.check ((6,38),5684) entries && (sample.check ((6,39),5584) entries && (sample.check ((6,40),5467) entries && (sample.check ((6,41),5304) entries && (sample.check ((6,42),5121) entries && (sample.check ((7,28),5210) entries && (sample.check ((7,29),5373) entries && (sample.check ((7,30),5500) entries && (sample.check ((7,31),5623) entries && (sample.check ((7,32),5708) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N45
