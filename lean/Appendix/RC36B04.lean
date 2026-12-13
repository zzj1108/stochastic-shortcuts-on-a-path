import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols4_0 : List Nat := columnHints% 36 4 24
private theorem check4_0 : sample.check ((4,24),2721) entries=true := by
  apply check_from_cache sample ((4,24),2721) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 36 4 25
private theorem check4_1 : sample.check ((4,25),2780) entries=true := by
  apply check_from_cache sample ((4,25),2780) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 36 4 26
private theorem check4_2 : sample.check ((4,26),2835) entries=true := by
  apply check_from_cache sample ((4,26),2835) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 36 4 27
private theorem check4_3 : sample.check ((4,27),2860) entries=true := by
  apply check_from_cache sample ((4,27),2860) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 36 4 28
private theorem check4_4 : sample.check ((4,28),2878) entries=true := by
  apply check_from_cache sample ((4,28),2878) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 36 4 29
private theorem check4_5 : sample.check ((4,29),2864) entries=true := by
  apply check_from_cache sample ((4,29),2864) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 36 4 30
private theorem check4_6 : sample.check ((4,30),2840) entries=true := by
  apply check_from_cache sample ((4,30),2840) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 36 4 31
private theorem check4_7 : sample.check ((4,31),2782) entries=true := by
  apply check_from_cache sample ((4,31),2782) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 36 4 32
private theorem check4_8 : sample.check ((4,32),2711) entries=true := by
  apply check_from_cache sample ((4,32),2711) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 36 4 33
private theorem check4_9 : sample.check ((4,33),2604) entries=true := by
  apply check_from_cache sample ((4,33),2604) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 36 4 34
private theorem check4_10 : sample.check ((4,34),2481) entries=true := by
  apply check_from_cache sample ((4,34),2481) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 36 4 35
private theorem check4_11 : sample.check ((4,35),2320) entries=true := by
  apply check_from_cache sample ((4,35),2320) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,24),2721) entries && (sample.check ((4,25),2780) entries && (sample.check ((4,26),2835) entries && (sample.check ((4,27),2860) entries && (sample.check ((4,28),2878) entries && (sample.check ((4,29),2864) entries && (sample.check ((4,30),2840) entries && (sample.check ((4,31),2782) entries && (sample.check ((4,32),2711) entries && (sample.check ((4,33),2604) entries && (sample.check ((4,34),2481) entries && (sample.check ((4,35),2320) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N36
