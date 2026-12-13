import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols2_0 : List Nat := columnHints% 37 2 26
private theorem check2_0 : sample.check ((2,26),2838) entries=true := by
  apply check_from_cache sample ((2,26),2838) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 37 2 27
private theorem check2_1 : sample.check ((2,27),2876) entries=true := by
  apply check_from_cache sample ((2,27),2876) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 37 2 28
private theorem check2_2 : sample.check ((2,28),2909) entries=true := by
  apply check_from_cache sample ((2,28),2909) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 37 2 29
private theorem check2_3 : sample.check ((2,29),2912) entries=true := by
  apply check_from_cache sample ((2,29),2912) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 37 2 30
private theorem check2_4 : sample.check ((2,30),2907) entries=true := by
  apply check_from_cache sample ((2,30),2907) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 37 2 31
private theorem check2_5 : sample.check ((2,31),2870) entries=true := by
  apply check_from_cache sample ((2,31),2870) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 37 2 32
private theorem check2_6 : sample.check ((2,32),2822) entries=true := by
  apply check_from_cache sample ((2,32),2822) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 37 2 33
private theorem check2_7 : sample.check ((2,33),2740) entries=true := by
  apply check_from_cache sample ((2,33),2740) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 37 2 34
private theorem check2_8 : sample.check ((2,34),2644) entries=true := by
  apply check_from_cache sample ((2,34),2644) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 37 2 35
private theorem check2_9 : sample.check ((2,35),2512) entries=true := by
  apply check_from_cache sample ((2,35),2512) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 37 3 21
private theorem check2_10 : sample.check ((3,21),2508) entries=true := by
  apply check_from_cache sample ((3,21),2508) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 37 3 22
private theorem check2_11 : sample.check ((3,22),2616) entries=true := by
  apply check_from_cache sample ((3,22),2616) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,26),2838) entries && (sample.check ((2,27),2876) entries && (sample.check ((2,28),2909) entries && (sample.check ((2,29),2912) entries && (sample.check ((2,30),2907) entries && (sample.check ((2,31),2870) entries && (sample.check ((2,32),2822) entries && (sample.check ((2,33),2740) entries && (sample.check ((2,34),2644) entries && (sample.check ((2,35),2512) entries && (sample.check ((3,21),2508) entries && (sample.check ((3,22),2616) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N37
