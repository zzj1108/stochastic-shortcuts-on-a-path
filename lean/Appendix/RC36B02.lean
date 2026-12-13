import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols2_0 : List Nat := columnHints% 36 2 29
private theorem check2_0 : sample.check ((2,29),2678) entries=true := by
  apply check_from_cache sample ((2,29),2678) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 36 2 30
private theorem check2_1 : sample.check ((2,30),2657) entries=true := by
  apply check_from_cache sample ((2,30),2657) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 36 2 31
private theorem check2_2 : sample.check ((2,31),2604) entries=true := by
  apply check_from_cache sample ((2,31),2604) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 36 2 32
private theorem check2_3 : sample.check ((2,32),2539) entries=true := by
  apply check_from_cache sample ((2,32),2539) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 36 2 33
private theorem check2_4 : sample.check ((2,33),2440) entries=true := by
  apply check_from_cache sample ((2,33),2440) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 36 2 34
private theorem check2_5 : sample.check ((2,34),2326) entries=true := by
  apply check_from_cache sample ((2,34),2326) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 36 3 21
private theorem check2_6 : sample.check ((3,21),2376) entries=true := by
  apply check_from_cache sample ((3,21),2376) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 36 3 22
private theorem check2_7 : sample.check ((3,22),2472) entries=true := by
  apply check_from_cache sample ((3,22),2472) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 36 3 23
private theorem check2_8 : sample.check ((3,23),2569) entries=true := by
  apply check_from_cache sample ((3,23),2569) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 36 3 24
private theorem check2_9 : sample.check ((3,24),2640) entries=true := by
  apply check_from_cache sample ((3,24),2640) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 36 3 25
private theorem check2_10 : sample.check ((3,25),2709) entries=true := by
  apply check_from_cache sample ((3,25),2709) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 36 3 26
private theorem check2_11 : sample.check ((3,26),2750) entries=true := by
  apply check_from_cache sample ((3,26),2750) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,29),2678) entries && (sample.check ((2,30),2657) entries && (sample.check ((2,31),2604) entries && (sample.check ((2,32),2539) entries && (sample.check ((2,33),2440) entries && (sample.check ((2,34),2326) entries && (sample.check ((3,21),2376) entries && (sample.check ((3,22),2472) entries && (sample.check ((3,23),2569) entries && (sample.check ((3,24),2640) entries && (sample.check ((3,25),2709) entries && (sample.check ((3,26),2750) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N36
