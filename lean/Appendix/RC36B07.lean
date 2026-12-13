import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols7_0 : List Nat := columnHints% 36 6 28
private theorem check7_0 : sample.check ((6,28),2961) entries=true := by
  apply check_from_cache sample ((6,28),2961) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 36 6 29
private theorem check7_1 : sample.check ((6,29),2948) entries=true := by
  apply check_from_cache sample ((6,29),2948) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 36 6 30
private theorem check7_2 : sample.check ((6,30),2924) entries=true := by
  apply check_from_cache sample ((6,30),2924) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 36 6 31
private theorem check7_3 : sample.check ((6,31),2864) entries=true := by
  apply check_from_cache sample ((6,31),2864) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 36 6 32
private theorem check7_4 : sample.check ((6,32),2790) entries=true := by
  apply check_from_cache sample ((6,32),2790) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 36 6 33
private theorem check7_5 : sample.check ((6,33),2678) entries=true := by
  apply check_from_cache sample ((6,33),2678) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 36 6 34
private theorem check7_6 : sample.check ((6,34),2549) entries=true := by
  apply check_from_cache sample ((6,34),2549) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 36 6 35
private theorem check7_7 : sample.check ((6,35),2380) entries=true := by
  apply check_from_cache sample ((6,35),2380) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 36 7 21
private theorem check7_8 : sample.check ((7,21),2443) entries=true := by
  apply check_from_cache sample ((7,21),2443) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 36 7 22
private theorem check7_9 : sample.check ((7,22),2562) entries=true := by
  apply check_from_cache sample ((7,22),2562) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 36 7 23
private theorem check7_10 : sample.check ((7,23),2680) entries=true := by
  apply check_from_cache sample ((7,23),2680) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 36 7 24
private theorem check7_11 : sample.check ((7,24),2768) entries=true := by
  apply check_from_cache sample ((7,24),2768) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,28),2961) entries && (sample.check ((6,29),2948) entries && (sample.check ((6,30),2924) entries && (sample.check ((6,31),2864) entries && (sample.check ((6,32),2790) entries && (sample.check ((6,33),2678) entries && (sample.check ((6,34),2549) entries && (sample.check ((6,35),2380) entries && (sample.check ((7,21),2443) entries && (sample.check ((7,22),2562) entries && (sample.check ((7,23),2680) entries && (sample.check ((7,24),2768) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N36
