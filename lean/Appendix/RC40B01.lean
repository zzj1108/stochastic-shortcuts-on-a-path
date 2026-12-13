import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols1_0 : List Nat := columnHints% 40 0 37
private theorem check1_0 : sample.check ((0,37),2964) entries=true := by
  apply check_from_cache sample ((0,37),2964) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 40 1 23
private theorem check1_1 : sample.check ((1,23),2899) entries=true := by
  apply check_from_cache sample ((1,23),2899) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 40 1 24
private theorem check1_2 : sample.check ((1,24),3014) entries=true := by
  apply check_from_cache sample ((1,24),3014) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 40 1 25
private theorem check1_3 : sample.check ((1,25),3132) entries=true := by
  apply check_from_cache sample ((1,25),3132) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 40 1 26
private theorem check1_4 : sample.check ((1,26),3224) entries=true := by
  apply check_from_cache sample ((1,26),3224) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 40 1 27
private theorem check1_5 : sample.check ((1,27),3316) entries=true := by
  apply check_from_cache sample ((1,27),3316) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 40 1 28
private theorem check1_6 : sample.check ((1,28),3380) entries=true := by
  apply check_from_cache sample ((1,28),3380) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 40 1 29
private theorem check1_7 : sample.check ((1,29),3441) entries=true := by
  apply check_from_cache sample ((1,29),3441) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 40 1 30
private theorem check1_8 : sample.check ((1,30),3472) entries=true := by
  apply check_from_cache sample ((1,30),3472) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 40 1 31
private theorem check1_9 : sample.check ((1,31),3497) entries=true := by
  apply check_from_cache sample ((1,31),3497) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 40 1 32
private theorem check1_10 : sample.check ((1,32),3490) entries=true := by
  apply check_from_cache sample ((1,32),3490) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 40 1 33
private theorem check1_11 : sample.check ((1,33),3474) entries=true := by
  apply check_from_cache sample ((1,33),3474) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,37),2964) entries && (sample.check ((1,23),2899) entries && (sample.check ((1,24),3014) entries && (sample.check ((1,25),3132) entries && (sample.check ((1,26),3224) entries && (sample.check ((1,27),3316) entries && (sample.check ((1,28),3380) entries && (sample.check ((1,29),3441) entries && (sample.check ((1,30),3472) entries && (sample.check ((1,31),3497) entries && (sample.check ((1,32),3490) entries && (sample.check ((1,33),3474) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N40
