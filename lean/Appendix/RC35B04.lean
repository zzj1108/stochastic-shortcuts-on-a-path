import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols4_0 : List Nat := columnHints% 35 3 31
private theorem check4_0 : sample.check ((3,31),2434) entries=true := by
  apply check_from_cache sample ((3,31),2434) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 35 3 32
private theorem check4_1 : sample.check ((3,32),2338) entries=true := by
  apply check_from_cache sample ((3,32),2338) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 35 3 33
private theorem check4_2 : sample.check ((3,33),2227) entries=true := by
  apply check_from_cache sample ((3,33),2227) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 35 3 34
private theorem check4_3 : sample.check ((3,34),2080) entries=true := by
  apply check_from_cache sample ((3,34),2080) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 35 4 19
private theorem check4_4 : sample.check ((4,19),2072) entries=true := by
  apply check_from_cache sample ((4,19),2072) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 35 4 20
private theorem check4_5 : sample.check ((4,20),2196) entries=true := by
  apply check_from_cache sample ((4,20),2196) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 35 4 21
private theorem check4_6 : sample.check ((4,21),2296) entries=true := by
  apply check_from_cache sample ((4,21),2296) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 35 4 22
private theorem check4_7 : sample.check ((4,22),2397) entries=true := by
  apply check_from_cache sample ((4,22),2397) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 35 4 23
private theorem check4_8 : sample.check ((4,23),2472) entries=true := by
  apply check_from_cache sample ((4,23),2472) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 35 4 24
private theorem check4_9 : sample.check ((4,24),2545) entries=true := by
  apply check_from_cache sample ((4,24),2545) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 35 4 25
private theorem check4_10 : sample.check ((4,25),2590) entries=true := by
  apply check_from_cache sample ((4,25),2590) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 35 4 26
private theorem check4_11 : sample.check ((4,26),2630) entries=true := by
  apply check_from_cache sample ((4,26),2630) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,31),2434) entries && (sample.check ((3,32),2338) entries && (sample.check ((3,33),2227) entries && (sample.check ((3,34),2080) entries && (sample.check ((4,19),2072) entries && (sample.check ((4,20),2196) entries && (sample.check ((4,21),2296) entries && (sample.check ((4,22),2397) entries && (sample.check ((4,23),2472) entries && (sample.check ((4,24),2545) entries && (sample.check ((4,25),2590) entries && (sample.check ((4,26),2630) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N35
