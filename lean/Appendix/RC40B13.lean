import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols13_0 : List Nat := columnHints% 40 8 35
private theorem check13_0 : sample.check ((8,35),3926) entries=true := by
  apply check_from_cache sample ((8,35),3926) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 40 8 36
private theorem check13_1 : sample.check ((8,36),3819) entries=true := by
  apply check_from_cache sample ((8,36),3819) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 40 8 37
private theorem check13_2 : sample.check ((8,37),3668) entries=true := by
  apply check_from_cache sample ((8,37),3668) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 40 8 38
private theorem check13_3 : sample.check ((8,38),3497) entries=true := by
  apply check_from_cache sample ((8,38),3497) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 40 8 39
private theorem check13_4 : sample.check ((8,39),3280) entries=true := by
  apply check_from_cache sample ((8,39),3280) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 40 9 22
private theorem check13_5 : sample.check ((9,22),3040) entries=true := by
  apply check_from_cache sample ((9,22),3040) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 40 9 23
private theorem check13_6 : sample.check ((9,23),3237) entries=true := by
  apply check_from_cache sample ((9,23),3237) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 40 9 24
private theorem check13_7 : sample.check ((9,24),3402) entries=true := by
  apply check_from_cache sample ((9,24),3402) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 40 9 25
private theorem check13_8 : sample.check ((9,25),3566) entries=true := by
  apply check_from_cache sample ((9,25),3566) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 40 9 26
private theorem check13_9 : sample.check ((9,26),3696) entries=true := by
  apply check_from_cache sample ((9,26),3696) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 40 9 27
private theorem check13_10 : sample.check ((9,27),3822) entries=true := by
  apply check_from_cache sample ((9,27),3822) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 40 9 28
private theorem check13_11 : sample.check ((9,28),3912) entries=true := by
  apply check_from_cache sample ((9,28),3912) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,35),3926) entries && (sample.check ((8,36),3819) entries && (sample.check ((8,37),3668) entries && (sample.check ((8,38),3497) entries && (sample.check ((8,39),3280) entries && (sample.check ((9,22),3040) entries && (sample.check ((9,23),3237) entries && (sample.check ((9,24),3402) entries && (sample.check ((9,25),3566) entries && (sample.check ((9,26),3696) entries && (sample.check ((9,27),3822) entries && (sample.check ((9,28),3912) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N40
