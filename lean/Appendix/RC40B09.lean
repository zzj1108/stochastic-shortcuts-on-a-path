import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols9_0 : List Nat := columnHints% 40 6 25
private theorem check9_0 : sample.check ((6,25),3642) entries=true := by
  apply check_from_cache sample ((6,25),3642) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 40 6 26
private theorem check9_1 : sample.check ((6,26),3767) entries=true := by
  apply check_from_cache sample ((6,26),3767) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 40 6 27
private theorem check9_2 : sample.check ((6,27),3860) entries=true := by
  apply check_from_cache sample ((6,27),3860) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 40 6 28
private theorem check9_3 : sample.check ((6,28),3949) entries=true := by
  apply check_from_cache sample ((6,28),3949) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 40 6 29
private theorem check9_4 : sample.check ((6,29),4004) entries=true := by
  apply check_from_cache sample ((6,29),4004) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 40 6 30
private theorem check9_5 : sample.check ((6,30),4052) entries=true := by
  apply check_from_cache sample ((6,30),4052) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 40 6 31
private theorem check9_6 : sample.check ((6,31),4064) entries=true := by
  apply check_from_cache sample ((6,31),4064) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 40 6 32
private theorem check9_7 : sample.check ((6,32),4066) entries=true := by
  apply check_from_cache sample ((6,32),4066) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 40 6 33
private theorem check9_8 : sample.check ((6,33),4030) entries=true := by
  apply check_from_cache sample ((6,33),4030) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 40 6 34
private theorem check9_9 : sample.check ((6,34),3981) entries=true := by
  apply check_from_cache sample ((6,34),3981) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 40 6 35
private theorem check9_10 : sample.check ((6,35),3892) entries=true := by
  apply check_from_cache sample ((6,35),3892) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 40 6 36
private theorem check9_11 : sample.check ((6,36),3787) entries=true := by
  apply check_from_cache sample ((6,36),3787) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,25),3642) entries && (sample.check ((6,26),3767) entries && (sample.check ((6,27),3860) entries && (sample.check ((6,28),3949) entries && (sample.check ((6,29),4004) entries && (sample.check ((6,30),4052) entries && (sample.check ((6,31),4064) entries && (sample.check ((6,32),4066) entries && (sample.check ((6,33),4030) entries && (sample.check ((6,34),3981) entries && (sample.check ((6,35),3892) entries && (sample.check ((6,36),3787) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N40
