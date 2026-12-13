import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols2_0 : List Nat := columnHints% 34 1 28
private theorem check2_0 : sample.check ((1,28),2132) entries=true := by
  apply check_from_cache sample ((1,28),2132) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 34 1 29
private theorem check2_1 : sample.check ((1,29),2103) entries=true := by
  apply check_from_cache sample ((1,29),2103) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 34 1 30
private theorem check2_2 : sample.check ((1,30),2044) entries=true := by
  apply check_from_cache sample ((1,30),2044) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 34 1 31
private theorem check2_3 : sample.check ((1,31),1973) entries=true := by
  apply check_from_cache sample ((1,31),1973) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 34 1 32
private theorem check2_4 : sample.check ((1,32),1870) entries=true := by
  apply check_from_cache sample ((1,32),1870) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 34 1 33
private theorem check2_5 : sample.check ((1,33),1752) entries=true := by
  apply check_from_cache sample ((1,33),1752) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 34 2 17
private theorem check2_6 : sample.check ((2,17),1624) entries=true := by
  apply check_from_cache sample ((2,17),1624) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 34 2 18
private theorem check2_7 : sample.check ((2,18),1742) entries=true := by
  apply check_from_cache sample ((2,18),1742) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 34 2 19
private theorem check2_8 : sample.check ((2,19),1840) entries=true := by
  apply check_from_cache sample ((2,19),1840) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 34 2 20
private theorem check2_9 : sample.check ((2,20),1942) entries=true := by
  apply check_from_cache sample ((2,20),1942) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 34 2 21
private theorem check2_10 : sample.check ((2,21),2022) entries=true := by
  apply check_from_cache sample ((2,21),2022) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 34 2 22
private theorem check2_11 : sample.check ((2,22),2103) entries=true := by
  apply check_from_cache sample ((2,22),2103) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,28),2132) entries && (sample.check ((1,29),2103) entries && (sample.check ((1,30),2044) entries && (sample.check ((1,31),1973) entries && (sample.check ((1,32),1870) entries && (sample.check ((1,33),1752) entries && (sample.check ((2,17),1624) entries && (sample.check ((2,18),1742) entries && (sample.check ((2,19),1840) entries && (sample.check ((2,20),1942) entries && (sample.check ((2,21),2022) entries && (sample.check ((2,22),2103) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N34
