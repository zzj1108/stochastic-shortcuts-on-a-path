import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols0_0 : List Nat := columnHints% 39 2 27
private theorem check0_0 : sample.check ((2,27),3284) entries=true := by
  apply check_from_cache sample ((2,27),3284) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 39 2 28
private theorem check0_1 : sample.check ((2,28),3347) entries=true := by
  apply check_from_cache sample ((2,28),3347) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 39 2 29
private theorem check0_2 : sample.check ((2,29),3380) entries=true := by
  apply check_from_cache sample ((2,29),3380) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 39 2 30
private theorem check0_3 : sample.check ((2,30),3407) entries=true := by
  apply check_from_cache sample ((2,30),3407) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 39 2 31
private theorem check0_4 : sample.check ((2,31),3402) entries=true := by
  apply check_from_cache sample ((2,31),3402) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 39 2 32
private theorem check0_5 : sample.check ((2,32),3388) entries=true := by
  apply check_from_cache sample ((2,32),3388) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 39 2 33
private theorem check0_6 : sample.check ((2,33),3340) entries=true := by
  apply check_from_cache sample ((2,33),3340) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 39 2 34
private theorem check0_7 : sample.check ((2,34),3280) entries=true := by
  apply check_from_cache sample ((2,34),3280) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 39 3 25
private theorem check0_8 : sample.check ((3,25),3261) entries=true := by
  apply check_from_cache sample ((3,25),3261) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 39 3 26
private theorem check0_9 : sample.check ((3,26),3344) entries=true := by
  apply check_from_cache sample ((3,26),3344) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 39 3 27
private theorem check0_10 : sample.check ((3,27),3425) entries=true := by
  apply check_from_cache sample ((3,27),3425) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 39 3 28
private theorem check0_11 : sample.check ((3,28),3476) entries=true := by
  apply check_from_cache sample ((3,28),3476) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,27),3284) entries && (sample.check ((2,28),3347) entries && (sample.check ((2,29),3380) entries && (sample.check ((2,30),3407) entries && (sample.check ((2,31),3402) entries && (sample.check ((2,32),3388) entries && (sample.check ((2,33),3340) entries && (sample.check ((2,34),3280) entries && (sample.check ((3,25),3261) entries && (sample.check ((3,26),3344) entries && (sample.check ((3,27),3425) entries && (sample.check ((3,28),3476) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N39
