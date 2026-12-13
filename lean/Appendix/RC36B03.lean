import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols3_0 : List Nat := columnHints% 36 3 27
private theorem check3_0 : sample.check ((3,27),2786) entries=true := by
  apply check_from_cache sample ((3,27),2786) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 36 3 28
private theorem check3_1 : sample.check ((3,28),2792) entries=true := by
  apply check_from_cache sample ((3,28),2792) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 36 3 29
private theorem check3_2 : sample.check ((3,29),2790) entries=true := by
  apply check_from_cache sample ((3,29),2790) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 36 3 30
private theorem check3_3 : sample.check ((3,30),2756) entries=true := by
  apply check_from_cache sample ((3,30),2756) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 36 3 31
private theorem check3_4 : sample.check ((3,31),2711) entries=true := by
  apply check_from_cache sample ((3,31),2711) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 36 3 32
private theorem check3_5 : sample.check ((3,32),2632) entries=true := by
  apply check_from_cache sample ((3,32),2632) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 36 3 33
private theorem check3_6 : sample.check ((3,33),2539) entries=true := by
  apply check_from_cache sample ((3,33),2539) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 36 3 34
private theorem check3_7 : sample.check ((3,34),2410) entries=true := by
  apply check_from_cache sample ((3,34),2410) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 36 4 20
private theorem check3_8 : sample.check ((4,20),2320) entries=true := by
  apply check_from_cache sample ((4,20),2320) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 36 4 21
private theorem check3_9 : sample.check ((4,21),2432) entries=true := by
  apply check_from_cache sample ((4,21),2432) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 36 4 22
private theorem check3_10 : sample.check ((4,22),2546) entries=true := by
  apply check_from_cache sample ((4,22),2546) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 36 4 23
private theorem check3_11 : sample.check ((4,23),2634) entries=true := by
  apply check_from_cache sample ((4,23),2634) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,27),2786) entries && (sample.check ((3,28),2792) entries && (sample.check ((3,29),2790) entries && (sample.check ((3,30),2756) entries && (sample.check ((3,31),2711) entries && (sample.check ((3,32),2632) entries && (sample.check ((3,33),2539) entries && (sample.check ((3,34),2410) entries && (sample.check ((4,20),2320) entries && (sample.check ((4,21),2432) entries && (sample.check ((4,22),2546) entries && (sample.check ((4,23),2634) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N36
