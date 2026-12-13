import Appendix.RC32Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private def cols3_0 : List Nat := columnHints% 32 6 22
private theorem check3_0 : sample.check ((6,22),1974) entries=true := by
  apply check_from_cache sample ((6,22),1974) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 32 6 23
private theorem check3_1 : sample.check ((6,23),2016) entries=true := by
  apply check_from_cache sample ((6,23),2016) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 32 6 24
private theorem check3_2 : sample.check ((6,24),2052) entries=true := by
  apply check_from_cache sample ((6,24),2052) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 32 6 25
private theorem check3_3 : sample.check ((6,25),2058) entries=true := by
  apply check_from_cache sample ((6,25),2058) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 32 6 26
private theorem check3_4 : sample.check ((6,26),2055) entries=true := by
  apply check_from_cache sample ((6,26),2055) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 32 6 27
private theorem check3_5 : sample.check ((6,27),2020) entries=true := by
  apply check_from_cache sample ((6,27),2020) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 32 6 28
private theorem check3_6 : sample.check ((6,28),1973) entries=true := by
  apply check_from_cache sample ((6,28),1973) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 32 6 29
private theorem check3_7 : sample.check ((6,29),1892) entries=true := by
  apply check_from_cache sample ((6,29),1892) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 32 7 21
private theorem check3_8 : sample.check ((7,21),1883) entries=true := by
  apply check_from_cache sample ((7,21),1883) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 32 7 22
private theorem check3_9 : sample.check ((7,22),1946) entries=true := by
  apply check_from_cache sample ((7,22),1946) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 32 7 23
private theorem check3_10 : sample.check ((7,23),2004) entries=true := by
  apply check_from_cache sample ((7,23),2004) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 32 7 24
private theorem check3_11 : sample.check ((7,24),2032) entries=true := by
  apply check_from_cache sample ((7,24),2032) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,22),1974) entries && (sample.check ((6,23),2016) entries && (sample.check ((6,24),2052) entries && (sample.check ((6,25),2058) entries && (sample.check ((6,26),2055) entries && (sample.check ((6,27),2020) entries && (sample.check ((6,28),1973) entries && (sample.check ((6,29),1892) entries && (sample.check ((7,21),1883) entries && (sample.check ((7,22),1946) entries && (sample.check ((7,23),2004) entries && (sample.check ((7,24),2032) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N32
