import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols1_0 : List Nat := columnHints% 39 3 29
private theorem check1_0 : sample.check ((3,29),3522) entries=true := by
  apply check_from_cache sample ((3,29),3522) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 39 3 30
private theorem check1_1 : sample.check ((3,30),3536) entries=true := by
  apply check_from_cache sample ((3,30),3536) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 39 3 31
private theorem check1_2 : sample.check ((3,31),3542) entries=true := by
  apply check_from_cache sample ((3,31),3542) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 39 3 32
private theorem check1_3 : sample.check ((3,32),3514) entries=true := by
  apply check_from_cache sample ((3,32),3514) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 39 3 33
private theorem check1_4 : sample.check ((3,33),3475) entries=true := by
  apply check_from_cache sample ((3,33),3475) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 39 3 34
private theorem check1_5 : sample.check ((3,34),3400) entries=true := by
  apply check_from_cache sample ((3,34),3400) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 39 3 35
private theorem check1_6 : sample.check ((3,35),3311) entries=true := by
  apply check_from_cache sample ((3,35),3311) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 39 4 24
private theorem check1_7 : sample.check ((4,24),3249) entries=true := by
  apply check_from_cache sample ((4,24),3249) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 39 4 25
private theorem check1_8 : sample.check ((4,25),3350) entries=true := by
  apply check_from_cache sample ((4,25),3350) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 39 4 26
private theorem check1_9 : sample.check ((4,26),3450) entries=true := by
  apply check_from_cache sample ((4,26),3450) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 39 4 27
private theorem check1_10 : sample.check ((4,27),3520) entries=true := by
  apply check_from_cache sample ((4,27),3520) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 39 4 28
private theorem check1_11 : sample.check ((4,28),3586) entries=true := by
  apply check_from_cache sample ((4,28),3586) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,29),3522) entries && (sample.check ((3,30),3536) entries && (sample.check ((3,31),3542) entries && (sample.check ((3,32),3514) entries && (sample.check ((3,33),3475) entries && (sample.check ((3,34),3400) entries && (sample.check ((3,35),3311) entries && (sample.check ((4,24),3249) entries && (sample.check ((4,25),3350) entries && (sample.check ((4,26),3450) entries && (sample.check ((4,27),3520) entries && (sample.check ((4,28),3586) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N39
