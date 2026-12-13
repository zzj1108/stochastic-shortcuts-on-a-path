import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols3_0 : List Nat := columnHints% 33 2 31
private theorem check3_0 : sample.check ((2,31),1806) entries=true := by
  apply check_from_cache sample ((2,31),1806) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 33 2 32
private theorem check3_1 : sample.check ((2,32),1690) entries=true := by
  apply check_from_cache sample ((2,32),1690) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 33 3 18
private theorem check3_2 : sample.check ((3,18),1708) entries=true := by
  apply check_from_cache sample ((3,18),1708) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 33 3 19
private theorem check3_3 : sample.check ((3,19),1813) entries=true := by
  apply check_from_cache sample ((3,19),1813) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 33 3 20
private theorem check3_4 : sample.check ((3,20),1896) entries=true := by
  apply check_from_cache sample ((3,20),1896) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 33 3 21
private theorem check3_5 : sample.check ((3,21),1980) entries=true := by
  apply check_from_cache sample ((3,21),1980) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 33 3 22
private theorem check3_6 : sample.check ((3,22),2040) entries=true := by
  apply check_from_cache sample ((3,22),2040) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 33 3 23
private theorem check3_7 : sample.check ((3,23),2098) entries=true := by
  apply check_from_cache sample ((3,23),2098) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 33 3 24
private theorem check3_8 : sample.check ((3,24),2130) entries=true := by
  apply check_from_cache sample ((3,24),2130) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 33 3 25
private theorem check3_9 : sample.check ((3,25),2157) entries=true := by
  apply check_from_cache sample ((3,25),2157) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 33 3 26
private theorem check3_10 : sample.check ((3,26),2156) entries=true := by
  apply check_from_cache sample ((3,26),2156) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 33 3 27
private theorem check3_11 : sample.check ((3,27),2147) entries=true := by
  apply check_from_cache sample ((3,27),2147) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,31),1806) entries && (sample.check ((2,32),1690) entries && (sample.check ((3,18),1708) entries && (sample.check ((3,19),1813) entries && (sample.check ((3,20),1896) entries && (sample.check ((3,21),1980) entries && (sample.check ((3,22),2040) entries && (sample.check ((3,23),2098) entries && (sample.check ((3,24),2130) entries && (sample.check ((3,25),2157) entries && (sample.check ((3,26),2156) entries && (sample.check ((3,27),2147) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N33
