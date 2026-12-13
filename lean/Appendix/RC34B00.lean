import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols0_0 : List Nat := columnHints% 34 0 20
private theorem check0_0 : sample.check ((0,20),1685) entries=true := by
  apply check_from_cache sample ((0,20),1685) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 34 0 21
private theorem check0_1 : sample.check ((0,21),1760) entries=true := by
  apply check_from_cache sample ((0,21),1760) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 34 0 22
private theorem check0_2 : sample.check ((0,22),1837) entries=true := by
  apply check_from_cache sample ((0,22),1837) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 34 0 23
private theorem check0_3 : sample.check ((0,23),1892) entries=true := by
  apply check_from_cache sample ((0,23),1892) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 34 0 24
private theorem check0_4 : sample.check ((0,24),1946) entries=true := by
  apply check_from_cache sample ((0,24),1946) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 34 0 25
private theorem check0_5 : sample.check ((0,25),1976) entries=true := by
  apply check_from_cache sample ((0,25),1976) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 34 0 26
private theorem check0_6 : sample.check ((0,26),2002) entries=true := by
  apply check_from_cache sample ((0,26),2002) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 34 0 27
private theorem check0_7 : sample.check ((0,27),2002) entries=true := by
  apply check_from_cache sample ((0,27),2002) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 34 0 28
private theorem check0_8 : sample.check ((0,28),1995) entries=true := by
  apply check_from_cache sample ((0,28),1995) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 34 0 29
private theorem check0_9 : sample.check ((0,29),1960) entries=true := by
  apply check_from_cache sample ((0,29),1960) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 34 0 30
private theorem check0_10 : sample.check ((0,30),1915) entries=true := by
  apply check_from_cache sample ((0,30),1915) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 34 0 31
private theorem check0_11 : sample.check ((0,31),1840) entries=true := by
  apply check_from_cache sample ((0,31),1840) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,20),1685) entries && (sample.check ((0,21),1760) entries && (sample.check ((0,22),1837) entries && (sample.check ((0,23),1892) entries && (sample.check ((0,24),1946) entries && (sample.check ((0,25),1976) entries && (sample.check ((0,26),2002) entries && (sample.check ((0,27),2002) entries && (sample.check ((0,28),1995) entries && (sample.check ((0,29),1960) entries && (sample.check ((0,30),1915) entries && (sample.check ((0,31),1840) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N34
