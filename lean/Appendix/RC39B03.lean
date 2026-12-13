import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols3_0 : List Nat := columnHints% 39 5 28
private theorem check3_0 : sample.check ((5,28),3652) entries=true := by
  apply check_from_cache sample ((5,28),3652) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 39 5 29
private theorem check3_1 : sample.check ((5,29),3701) entries=true := by
  apply check_from_cache sample ((5,29),3701) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 39 5 30
private theorem check3_2 : sample.check ((5,30),3716) entries=true := by
  apply check_from_cache sample ((5,30),3716) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 39 5 31
private theorem check3_3 : sample.check ((5,31),3722) entries=true := by
  apply check_from_cache sample ((5,31),3722) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 39 5 32
private theorem check3_4 : sample.check ((5,32),3692) entries=true := by
  apply check_from_cache sample ((5,32),3692) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 39 5 33
private theorem check3_5 : sample.check ((5,33),3650) entries=true := by
  apply check_from_cache sample ((5,33),3650) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 39 5 34
private theorem check3_6 : sample.check ((5,34),3570) entries=true := by
  apply check_from_cache sample ((5,34),3570) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 39 5 35
private theorem check3_7 : sample.check ((5,35),3475) entries=true := by
  apply check_from_cache sample ((5,35),3475) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 39 5 36
private theorem check3_8 : sample.check ((5,36),3340) entries=true := by
  apply check_from_cache sample ((5,36),3340) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 39 6 24
private theorem check3_9 : sample.check ((6,24),3333) entries=true := by
  apply check_from_cache sample ((6,24),3333) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 39 6 25
private theorem check3_10 : sample.check ((6,25),3444) entries=true := by
  apply check_from_cache sample ((6,25),3444) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 39 6 26
private theorem check3_11 : sample.check ((6,26),3553) entries=true := by
  apply check_from_cache sample ((6,26),3553) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,28),3652) entries && (sample.check ((5,29),3701) entries && (sample.check ((5,30),3716) entries && (sample.check ((5,31),3722) entries && (sample.check ((5,32),3692) entries && (sample.check ((5,33),3650) entries && (sample.check ((5,34),3570) entries && (sample.check ((5,35),3475) entries && (sample.check ((5,36),3340) entries && (sample.check ((6,24),3333) entries && (sample.check ((6,25),3444) entries && (sample.check ((6,26),3553) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N39
