import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols1_0 : List Nat := columnHints% 41 1 35
private theorem check1_0 : sample.check ((1,35),3684) entries=true := by
  apply check_from_cache sample ((1,35),3684) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 41 1 36
private theorem check1_1 : sample.check ((1,36),3604) entries=true := by
  apply check_from_cache sample ((1,36),3604) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 41 1 37
private theorem check1_2 : sample.check ((1,37),3510) entries=true := by
  apply check_from_cache sample ((1,37),3510) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 41 2 26
private theorem check1_3 : sample.check ((2,26),3598) entries=true := by
  apply check_from_cache sample ((2,26),3598) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 41 2 27
private theorem check1_4 : sample.check ((2,27),3692) entries=true := by
  apply check_from_cache sample ((2,27),3692) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 41 2 28
private theorem check1_5 : sample.check ((2,28),3785) entries=true := by
  apply check_from_cache sample ((2,28),3785) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 41 2 29
private theorem check1_6 : sample.check ((2,29),3848) entries=true := by
  apply check_from_cache sample ((2,29),3848) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 41 2 30
private theorem check1_7 : sample.check ((2,30),3907) entries=true := by
  apply check_from_cache sample ((2,30),3907) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 41 2 31
private theorem check1_8 : sample.check ((2,31),3934) entries=true := by
  apply check_from_cache sample ((2,31),3934) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 41 2 32
private theorem check1_9 : sample.check ((2,32),3954) entries=true := by
  apply check_from_cache sample ((2,32),3954) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 41 2 33
private theorem check1_10 : sample.check ((2,33),3940) entries=true := by
  apply check_from_cache sample ((2,33),3940) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 41 2 34
private theorem check1_11 : sample.check ((2,34),3916) entries=true := by
  apply check_from_cache sample ((2,34),3916) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,35),3684) entries && (sample.check ((1,36),3604) entries && (sample.check ((1,37),3510) entries && (sample.check ((2,26),3598) entries && (sample.check ((2,27),3692) entries && (sample.check ((2,28),3785) entries && (sample.check ((2,29),3848) entries && (sample.check ((2,30),3907) entries && (sample.check ((2,31),3934) entries && (sample.check ((2,32),3954) entries && (sample.check ((2,33),3940) entries && (sample.check ((2,34),3916) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N41
