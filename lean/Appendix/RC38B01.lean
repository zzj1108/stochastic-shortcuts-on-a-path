import Appendix.RC38Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N38
open Cert
private def cols1_0 : List Nat := columnHints% 38 5 30
private theorem check1_0 : sample.check ((5,30),3440) entries=true := by
  apply check_from_cache sample ((5,30),3440) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 38 5 31
private theorem check1_1 : sample.check ((5,31),3428) entries=true := by
  apply check_from_cache sample ((5,31),3428) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 38 5 32
private theorem check1_2 : sample.check ((5,32),3380) entries=true := by
  apply check_from_cache sample ((5,32),3380) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 38 5 33
private theorem check1_3 : sample.check ((5,33),3319) entries=true := by
  apply check_from_cache sample ((5,33),3319) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 38 6 26
private theorem check1_4 : sample.check ((6,26),3339) entries=true := by
  apply check_from_cache sample ((6,26),3339) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 38 6 27
private theorem check1_5 : sample.check ((6,27),3400) entries=true := by
  apply check_from_cache sample ((6,27),3400) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 38 6 28
private theorem check1_6 : sample.check ((6,28),3455) entries=true := by
  apply check_from_cache sample ((6,28),3455) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 38 6 29
private theorem check1_7 : sample.check ((6,29),3476) entries=true := by
  apply check_from_cache sample ((6,29),3476) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 38 6 30
private theorem check1_8 : sample.check ((6,30),3488) entries=true := by
  apply check_from_cache sample ((6,30),3488) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 38 6 31
private theorem check1_9 : sample.check ((6,31),3464) entries=true := by
  apply check_from_cache sample ((6,31),3464) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 38 6 32
private theorem check1_10 : sample.check ((6,32),3428) entries=true := by
  apply check_from_cache sample ((6,32),3428) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 38 6 33
private theorem check1_11 : sample.check ((6,33),3354) entries=true := by
  apply check_from_cache sample ((6,33),3354) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,30),3440) entries && (sample.check ((5,31),3428) entries && (sample.check ((5,32),3380) entries && (sample.check ((5,33),3319) entries && (sample.check ((6,26),3339) entries && (sample.check ((6,27),3400) entries && (sample.check ((6,28),3455) entries && (sample.check ((6,29),3476) entries && (sample.check ((6,30),3488) entries && (sample.check ((6,31),3464) entries && (sample.check ((6,32),3428) entries && (sample.check ((6,33),3354) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N38
