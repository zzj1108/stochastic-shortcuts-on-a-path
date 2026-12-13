import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols5_0 : List Nat := columnHints% 31 4 23
private theorem check5_0 : sample.check ((4,23),1824) entries=true := by
  apply check_from_cache sample ((4,23),1824) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 31 4 24
private theorem check5_1 : sample.check ((4,24),1841) entries=true := by
  apply check_from_cache sample ((4,24),1841) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 31 4 25
private theorem check5_2 : sample.check ((4,25),1830) entries=true := by
  apply check_from_cache sample ((4,25),1830) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 31 4 26
private theorem check5_3 : sample.check ((4,26),1810) entries=true := by
  apply check_from_cache sample ((4,26),1810) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 31 4 27
private theorem check5_4 : sample.check ((4,27),1760) entries=true := by
  apply check_from_cache sample ((4,27),1760) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 31 4 28
private theorem check5_5 : sample.check ((4,28),1698) entries=true := by
  apply check_from_cache sample ((4,28),1698) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 31 4 29
private theorem check5_6 : sample.check ((4,29),1604) entries=true := by
  apply check_from_cache sample ((4,29),1604) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 31 4 30
private theorem check5_7 : sample.check ((4,30),1495) entries=true := by
  apply check_from_cache sample ((4,30),1495) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 31 5 16
private theorem check5_8 : sample.check ((5,16),1340) entries=true := by
  apply check_from_cache sample ((5,16),1340) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 31 5 17
private theorem check5_9 : sample.check ((5,17),1454) entries=true := by
  apply check_from_cache sample ((5,17),1454) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 31 5 18
private theorem check5_10 : sample.check ((5,18),1546) entries=true := by
  apply check_from_cache sample ((5,18),1546) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 31 5 19
private theorem check5_11 : sample.check ((5,19),1639) entries=true := by
  apply check_from_cache sample ((5,19),1639) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,23),1824) entries && (sample.check ((4,24),1841) entries && (sample.check ((4,25),1830) entries && (sample.check ((4,26),1810) entries && (sample.check ((4,27),1760) entries && (sample.check ((4,28),1698) entries && (sample.check ((4,29),1604) entries && (sample.check ((4,30),1495) entries && (sample.check ((5,16),1340) entries && (sample.check ((5,17),1454) entries && (sample.check ((5,18),1546) entries && (sample.check ((5,19),1639) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N31
