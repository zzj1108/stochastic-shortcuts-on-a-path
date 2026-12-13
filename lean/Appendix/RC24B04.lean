import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols4_0 : List Nat := columnHints% 24 3 14
private theorem check4_0 : sample.check ((3,14),700) entries=true := by
  apply check_from_cache sample ((3,14),700) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 24 3 15
private theorem check4_1 : sample.check ((3,15),751) entries=true := by
  apply check_from_cache sample ((3,15),751) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 24 3 16
private theorem check4_2 : sample.check ((3,16),784) entries=true := by
  apply check_from_cache sample ((3,16),784) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 24 3 17
private theorem check4_3 : sample.check ((3,17),815) entries=true := by
  apply check_from_cache sample ((3,17),815) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 24 3 18
private theorem check4_4 : sample.check ((3,18),826) entries=true := by
  apply check_from_cache sample ((3,18),826) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 24 3 19
private theorem check4_5 : sample.check ((3,19),832) entries=true := by
  apply check_from_cache sample ((3,19),832) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 24 3 20
private theorem check4_6 : sample.check ((3,20),816) entries=true := by
  apply check_from_cache sample ((3,20),816) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 24 3 21
private theorem check4_7 : sample.check ((3,21),792) entries=true := by
  apply check_from_cache sample ((3,21),792) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 24 3 22
private theorem check4_8 : sample.check ((3,22),744) entries=true := by
  apply check_from_cache sample ((3,22),744) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 24 3 23
private theorem check4_9 : sample.check ((3,23),685) entries=true := by
  apply check_from_cache sample ((3,23),685) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 24 4 10
private theorem check4_10 : sample.check ((4,10),427) entries=true := by
  apply check_from_cache sample ((4,10),427) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 24 4 11
private theorem check4_11 : sample.check ((4,11),500) entries=true := by
  apply check_from_cache sample ((4,11),500) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,14),700) entries && (sample.check ((3,15),751) entries && (sample.check ((3,16),784) entries && (sample.check ((3,17),815) entries && (sample.check ((3,18),826) entries && (sample.check ((3,19),832) entries && (sample.check ((3,20),816) entries && (sample.check ((3,21),792) entries && (sample.check ((3,22),744) entries && (sample.check ((3,23),685) entries && (sample.check ((4,10),427) entries && (sample.check ((4,11),500) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N24
