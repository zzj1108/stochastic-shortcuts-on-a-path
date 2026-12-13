import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols10_0 : List Nat := columnHints% 36 8 34
private theorem check10_0 : sample.check ((8,34),2540) entries=true := by
  apply check_from_cache sample ((8,34),2540) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 36 8 35
private theorem check10_1 : sample.check ((8,35),2366) entries=true := by
  apply check_from_cache sample ((8,35),2366) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 36 9 22
private theorem check10_2 : sample.check ((9,22),2440) entries=true := by
  apply check_from_cache sample ((9,22),2440) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 36 9 23
private theorem check10_3 : sample.check ((9,23),2573) entries=true := by
  apply check_from_cache sample ((9,23),2573) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 36 9 24
private theorem check10_4 : sample.check ((9,24),2674) entries=true := by
  apply check_from_cache sample ((9,24),2674) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 36 9 25
private theorem check10_5 : sample.check ((9,25),2770) entries=true := by
  apply check_from_cache sample ((9,25),2770) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 36 9 26
private theorem check10_6 : sample.check ((9,26),2832) entries=true := by
  apply check_from_cache sample ((9,26),2832) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 36 9 27
private theorem check10_7 : sample.check ((9,27),2886) entries=true := by
  apply check_from_cache sample ((9,27),2886) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 36 9 28
private theorem check10_8 : sample.check ((9,28),2904) entries=true := by
  apply check_from_cache sample ((9,28),2904) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 36 9 29
private theorem check10_9 : sample.check ((9,29),2911) entries=true := by
  apply check_from_cache sample ((9,29),2911) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 36 9 30
private theorem check10_10 : sample.check ((9,30),2880) entries=true := by
  apply check_from_cache sample ((9,30),2880) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 36 9 31
private theorem check10_11 : sample.check ((9,31),2835) entries=true := by
  apply check_from_cache sample ((9,31),2835) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,34),2540) entries && (sample.check ((8,35),2366) entries && (sample.check ((9,22),2440) entries && (sample.check ((9,23),2573) entries && (sample.check ((9,24),2674) entries && (sample.check ((9,25),2770) entries && (sample.check ((9,26),2832) entries && (sample.check ((9,27),2886) entries && (sample.check ((9,28),2904) entries && (sample.check ((9,29),2911) entries && (sample.check ((9,30),2880) entries && (sample.check ((9,31),2835) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N36
