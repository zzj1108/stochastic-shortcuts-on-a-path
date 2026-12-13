import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols3_0 : List Nat := columnHints% 34 2 23
private theorem check3_0 : sample.check ((2,23),2160) entries=true := by
  apply check_from_cache sample ((2,23),2160) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 34 2 24
private theorem check3_1 : sample.check ((2,24),2215) entries=true := by
  apply check_from_cache sample ((2,24),2215) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 34 2 25
private theorem check3_2 : sample.check ((2,25),2244) entries=true := by
  apply check_from_cache sample ((2,25),2244) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 34 2 26
private theorem check3_3 : sample.check ((2,26),2268) entries=true := by
  apply check_from_cache sample ((2,26),2268) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 34 2 27
private theorem check3_4 : sample.check ((2,27),2264) entries=true := by
  apply check_from_cache sample ((2,27),2264) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 34 2 28
private theorem check3_5 : sample.check ((2,28),2252) entries=true := by
  apply check_from_cache sample ((2,28),2252) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 34 2 29
private theorem check3_6 : sample.check ((2,29),2210) entries=true := by
  apply check_from_cache sample ((2,29),2210) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 34 2 30
private theorem check3_7 : sample.check ((2,30),2157) entries=true := by
  apply check_from_cache sample ((2,30),2157) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 34 2 31
private theorem check3_8 : sample.check ((2,31),2072) entries=true := by
  apply check_from_cache sample ((2,31),2072) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 34 2 32
private theorem check3_9 : sample.check ((2,32),1973) entries=true := by
  apply check_from_cache sample ((2,32),1973) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 34 2 33
private theorem check3_10 : sample.check ((2,33),1840) entries=true := by
  apply check_from_cache sample ((2,33),1840) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 34 3 17
private theorem check3_11 : sample.check ((3,17),1695) entries=true := by
  apply check_from_cache sample ((3,17),1695) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,23),2160) entries && (sample.check ((2,24),2215) entries && (sample.check ((2,25),2244) entries && (sample.check ((2,26),2268) entries && (sample.check ((2,27),2264) entries && (sample.check ((2,28),2252) entries && (sample.check ((2,29),2210) entries && (sample.check ((2,30),2157) entries && (sample.check ((2,31),2072) entries && (sample.check ((2,32),1973) entries && (sample.check ((2,33),1840) entries && (sample.check ((3,17),1695) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N34
