import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols5_0 : List Nat := columnHints% 34 3 30
private theorem check5_0 : sample.check ((3,30),2236) entries=true := by
  apply check_from_cache sample ((3,30),2236) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 34 3 31
private theorem check5_1 : sample.check ((3,31),2157) entries=true := by
  apply check_from_cache sample ((3,31),2157) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 34 3 32
private theorem check5_2 : sample.check ((3,32),2044) entries=true := by
  apply check_from_cache sample ((3,32),2044) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 34 3 33
private theorem check5_3 : sample.check ((3,33),1915) entries=true := by
  apply check_from_cache sample ((3,33),1915) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 34 4 17
private theorem check5_4 : sample.check ((4,17),1720) entries=true := by
  apply check_from_cache sample ((4,17),1720) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 34 4 18
private theorem check5_5 : sample.check ((4,18),1851) entries=true := by
  apply check_from_cache sample ((4,18),1851) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 34 4 19
private theorem check5_6 : sample.check ((4,19),1960) entries=true := by
  apply check_from_cache sample ((4,19),1960) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 34 4 20
private theorem check5_7 : sample.check ((4,20),2072) entries=true := by
  apply check_from_cache sample ((4,20),2072) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 34 4 21
private theorem check5_8 : sample.check ((4,21),2160) entries=true := by
  apply check_from_cache sample ((4,21),2160) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 34 4 22
private theorem check5_9 : sample.check ((4,22),2248) entries=true := by
  apply check_from_cache sample ((4,22),2248) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 34 4 23
private theorem check5_10 : sample.check ((4,23),2310) entries=true := by
  apply check_from_cache sample ((4,23),2310) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 34 4 24
private theorem check5_11 : sample.check ((4,24),2369) entries=true := by
  apply check_from_cache sample ((4,24),2369) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,30),2236) entries && (sample.check ((3,31),2157) entries && (sample.check ((3,32),2044) entries && (sample.check ((3,33),1915) entries && (sample.check ((4,17),1720) entries && (sample.check ((4,18),1851) entries && (sample.check ((4,19),1960) entries && (sample.check ((4,20),2072) entries && (sample.check ((4,21),2160) entries && (sample.check ((4,22),2248) entries && (sample.check ((4,23),2310) entries && (sample.check ((4,24),2369) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N34
