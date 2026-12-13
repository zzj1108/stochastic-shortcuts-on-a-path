import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols5_0 : List Nat := columnHints% 39 7 26
private theorem check5_0 : sample.check ((7,26),3552) entries=true := by
  apply check_from_cache sample ((7,26),3552) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 39 7 27
private theorem check5_1 : sample.check ((7,27),3648) entries=true := by
  apply check_from_cache sample ((7,27),3648) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 39 7 28
private theorem check5_2 : sample.check ((7,28),3710) entries=true := by
  apply check_from_cache sample ((7,28),3710) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 39 7 29
private theorem check5_3 : sample.check ((7,29),3765) entries=true := by
  apply check_from_cache sample ((7,29),3765) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 39 7 30
private theorem check5_4 : sample.check ((7,30),3784) entries=true := by
  apply check_from_cache sample ((7,30),3784) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 39 7 31
private theorem check5_5 : sample.check ((7,31),3793) entries=true := by
  apply check_from_cache sample ((7,31),3793) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 39 7 32
private theorem check5_6 : sample.check ((7,32),3764) entries=true := by
  apply check_from_cache sample ((7,32),3764) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 39 7 33
private theorem check5_7 : sample.check ((7,33),3722) entries=true := by
  apply check_from_cache sample ((7,33),3722) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 39 7 34
private theorem check5_8 : sample.check ((7,34),3640) entries=true := by
  apply check_from_cache sample ((7,34),3640) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 39 7 35
private theorem check5_9 : sample.check ((7,35),3542) entries=true := by
  apply check_from_cache sample ((7,35),3542) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 39 7 36
private theorem check5_10 : sample.check ((7,36),3402) entries=true := by
  apply check_from_cache sample ((7,36),3402) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 39 8 24
private theorem check5_11 : sample.check ((8,24),3292) entries=true := by
  apply check_from_cache sample ((8,24),3292) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,26),3552) entries && (sample.check ((7,27),3648) entries && (sample.check ((7,28),3710) entries && (sample.check ((7,29),3765) entries && (sample.check ((7,30),3784) entries && (sample.check ((7,31),3793) entries && (sample.check ((7,32),3764) entries && (sample.check ((7,33),3722) entries && (sample.check ((7,34),3640) entries && (sample.check ((7,35),3542) entries && (sample.check ((7,36),3402) entries && (sample.check ((8,24),3292) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N39
