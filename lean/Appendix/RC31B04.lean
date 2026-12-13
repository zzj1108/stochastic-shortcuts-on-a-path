import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols4_0 : List Nat := columnHints% 31 3 26
private theorem check4_0 : sample.check ((3,26),1760) entries=true := by
  apply check_from_cache sample ((3,26),1760) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 31 3 27
private theorem check4_1 : sample.check ((3,27),1721) entries=true := by
  apply check_from_cache sample ((3,27),1721) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 31 3 28
private theorem check4_2 : sample.check ((3,28),1652) entries=true := by
  apply check_from_cache sample ((3,28),1652) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 31 3 29
private theorem check4_3 : sample.check ((3,29),1570) entries=true := by
  apply check_from_cache sample ((3,29),1570) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 31 3 30
private theorem check4_4 : sample.check ((3,30),1456) entries=true := by
  apply check_from_cache sample ((3,30),1456) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 31 4 16
private theorem check4_5 : sample.check ((4,16),1355) entries=true := by
  apply check_from_cache sample ((4,16),1355) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 31 4 17
private theorem check4_6 : sample.check ((4,17),1450) entries=true := by
  apply check_from_cache sample ((4,17),1450) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 31 4 18
private theorem check4_7 : sample.check ((4,18),1548) entries=true := by
  apply check_from_cache sample ((4,18),1548) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 31 4 19
private theorem check4_8 : sample.check ((4,19),1624) entries=true := by
  apply check_from_cache sample ((4,19),1624) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 31 4 20
private theorem check4_9 : sample.check ((4,20),1700) entries=true := by
  apply check_from_cache sample ((4,20),1700) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 31 4 21
private theorem check4_10 : sample.check ((4,21),1752) entries=true := by
  apply check_from_cache sample ((4,21),1752) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 31 4 22
private theorem check4_11 : sample.check ((4,22),1801) entries=true := by
  apply check_from_cache sample ((4,22),1801) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,26),1760) entries && (sample.check ((3,27),1721) entries && (sample.check ((3,28),1652) entries && (sample.check ((3,29),1570) entries && (sample.check ((3,30),1456) entries && (sample.check ((4,16),1355) entries && (sample.check ((4,17),1450) entries && (sample.check ((4,18),1548) entries && (sample.check ((4,19),1624) entries && (sample.check ((4,20),1700) entries && (sample.check ((4,21),1752) entries && (sample.check ((4,22),1801) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N31
