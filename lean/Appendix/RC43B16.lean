import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private theorem check16_0 : sample.check ((12,41),4186) entries=true := by decide +kernel
private theorem check16_1 : sample.check ((13,28),4228) entries=true := by decide +kernel
private def cols16_2 : List Nat := columnHints% 43 13 29
private theorem check16_2 : sample.check ((13,29),4403) entries=true := by
  apply check_from_cache sample ((13,29),4403) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 43 13 30
private theorem check16_3 : sample.check ((13,30),4536) entries=true := by
  apply check_from_cache sample ((13,30),4536) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 43 13 31
private theorem check16_4 : sample.check ((13,31),4660) entries=true := by
  apply check_from_cache sample ((13,31),4660) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 43 13 32
private theorem check16_5 : sample.check ((13,32),4740) entries=true := by
  apply check_from_cache sample ((13,32),4740) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 43 13 33
private theorem check16_6 : sample.check ((13,33),4808) entries=true := by
  apply check_from_cache sample ((13,33),4808) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 43 13 34
private theorem check16_7 : sample.check ((13,34),4830) entries=true := by
  apply check_from_cache sample ((13,34),4830) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 43 13 35
private theorem check16_8 : sample.check ((13,35),4837) entries=true := by
  apply check_from_cache sample ((13,35),4837) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 43 13 36
private theorem check16_9 : sample.check ((13,36),4796) entries=true := by
  apply check_from_cache sample ((13,36),4796) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 43 13 37
private theorem check16_10 : sample.check ((13,37),4737) entries=true := by
  apply check_from_cache sample ((13,37),4737) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 43 13 38
private theorem check16_11 : sample.check ((13,38),4628) entries=true := by
  apply check_from_cache sample ((13,38),4628) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,41),4186) entries && (sample.check ((13,28),4228) entries && (sample.check ((13,29),4403) entries && (sample.check ((13,30),4536) entries && (sample.check ((13,31),4660) entries && (sample.check ((13,32),4740) entries && (sample.check ((13,33),4808) entries && (sample.check ((13,34),4830) entries && (sample.check ((13,35),4837) entries && (sample.check ((13,36),4796) entries && (sample.check ((13,37),4737) entries && (sample.check ((13,38),4628) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N43
