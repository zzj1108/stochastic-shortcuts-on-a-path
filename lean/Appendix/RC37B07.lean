import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols7_0 : List Nat := columnHints% 37 6 21
private theorem check7_0 : sample.check ((6,21),2604) entries=true := by
  apply check_from_cache sample ((6,21),2604) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 37 6 22
private theorem check7_1 : sample.check ((6,22),2744) entries=true := by
  apply check_from_cache sample ((6,22),2744) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 37 6 23
private theorem check7_2 : sample.check ((6,23),2856) entries=true := by
  apply check_from_cache sample ((6,23),2856) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 37 6 24
private theorem check7_3 : sample.check ((6,24),2967) entries=true := by
  apply check_from_cache sample ((6,24),2967) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 37 6 25
private theorem check7_4 : sample.check ((6,25),3048) entries=true := by
  apply check_from_cache sample ((6,25),3048) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 37 6 26
private theorem check7_5 : sample.check ((6,26),3125) entries=true := by
  apply check_from_cache sample ((6,26),3125) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 37 6 27
private theorem check7_6 : sample.check ((6,27),3170) entries=true := by
  apply check_from_cache sample ((6,27),3170) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 37 6 28
private theorem check7_7 : sample.check ((6,28),3208) entries=true := by
  apply check_from_cache sample ((6,28),3208) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 37 6 29
private theorem check7_8 : sample.check ((6,29),3212) entries=true := by
  apply check_from_cache sample ((6,29),3212) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 37 6 30
private theorem check7_9 : sample.check ((6,30),3206) entries=true := by
  apply check_from_cache sample ((6,30),3206) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 37 6 31
private theorem check7_10 : sample.check ((6,31),3164) entries=true := by
  apply check_from_cache sample ((6,31),3164) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 37 6 32
private theorem check7_11 : sample.check ((6,32),3109) entries=true := by
  apply check_from_cache sample ((6,32),3109) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,21),2604) entries && (sample.check ((6,22),2744) entries && (sample.check ((6,23),2856) entries && (sample.check ((6,24),2967) entries && (sample.check ((6,25),3048) entries && (sample.check ((6,26),3125) entries && (sample.check ((6,27),3170) entries && (sample.check ((6,28),3208) entries && (sample.check ((6,29),3212) entries && (sample.check ((6,30),3206) entries && (sample.check ((6,31),3164) entries && (sample.check ((6,32),3109) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N37
