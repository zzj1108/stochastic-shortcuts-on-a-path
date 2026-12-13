import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols4_0 : List Nat := columnHints% 39 6 27
private theorem check4_0 : sample.check ((6,27),3630) entries=true := by
  apply check_from_cache sample ((6,27),3630) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 39 6 28
private theorem check4_1 : sample.check ((6,28),3702) entries=true := by
  apply check_from_cache sample ((6,28),3702) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 39 6 29
private theorem check4_2 : sample.check ((6,29),3740) entries=true := by
  apply check_from_cache sample ((6,29),3740) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 39 6 30
private theorem check4_3 : sample.check ((6,30),3770) entries=true := by
  apply check_from_cache sample ((6,30),3770) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 39 6 31
private theorem check4_4 : sample.check ((6,31),3764) entries=true := by
  apply check_from_cache sample ((6,31),3764) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 39 6 32
private theorem check4_5 : sample.check ((6,32),3747) entries=true := by
  apply check_from_cache sample ((6,32),3747) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 39 6 33
private theorem check4_6 : sample.check ((6,33),3692) entries=true := by
  apply check_from_cache sample ((6,33),3692) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 39 6 34
private theorem check4_7 : sample.check ((6,34),3623) entries=true := by
  apply check_from_cache sample ((6,34),3623) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 39 6 35
private theorem check4_8 : sample.check ((6,35),3514) entries=true := by
  apply check_from_cache sample ((6,35),3514) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 39 6 36
private theorem check4_9 : sample.check ((6,36),3388) entries=true := by
  apply check_from_cache sample ((6,36),3388) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 39 7 24
private theorem check4_10 : sample.check ((7,24),3320) entries=true := by
  apply check_from_cache sample ((7,24),3320) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 39 7 25
private theorem check4_11 : sample.check ((7,25),3452) entries=true := by
  apply check_from_cache sample ((7,25),3452) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,27),3630) entries && (sample.check ((6,28),3702) entries && (sample.check ((6,29),3740) entries && (sample.check ((6,30),3770) entries && (sample.check ((6,31),3764) entries && (sample.check ((6,32),3747) entries && (sample.check ((6,33),3692) entries && (sample.check ((6,34),3623) entries && (sample.check ((6,35),3514) entries && (sample.check ((6,36),3388) entries && (sample.check ((7,24),3320) entries && (sample.check ((7,25),3452) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N39
