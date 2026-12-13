import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols2_0 : List Nat := columnHints% 39 4 29
private theorem check2_0 : sample.check ((4,29),3620) entries=true := by
  apply check_from_cache sample ((4,29),3620) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 39 4 30
private theorem check2_1 : sample.check ((4,30),3647) entries=true := by
  apply check_from_cache sample ((4,30),3647) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 39 4 31
private theorem check2_2 : sample.check ((4,31),3640) entries=true := by
  apply check_from_cache sample ((4,31),3640) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 39 4 32
private theorem check2_3 : sample.check ((4,32),3623) entries=true := by
  apply check_from_cache sample ((4,32),3623) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 39 4 33
private theorem check2_4 : sample.check ((4,33),3570) entries=true := by
  apply check_from_cache sample ((4,33),3570) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 39 4 34
private theorem check2_5 : sample.check ((4,34),3504) entries=true := by
  apply check_from_cache sample ((4,34),3504) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 39 4 35
private theorem check2_6 : sample.check ((4,35),3400) entries=true := by
  apply check_from_cache sample ((4,35),3400) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 39 4 36
private theorem check2_7 : sample.check ((4,36),3280) entries=true := by
  apply check_from_cache sample ((4,36),3280) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 39 5 24
private theorem check2_8 : sample.check ((5,24),3300) entries=true := by
  apply check_from_cache sample ((5,24),3300) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 39 5 25
private theorem check2_9 : sample.check ((5,25),3420) entries=true := by
  apply check_from_cache sample ((5,25),3420) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 39 5 26
private theorem check2_10 : sample.check ((5,26),3510) entries=true := by
  apply check_from_cache sample ((5,26),3510) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 39 5 27
private theorem check2_11 : sample.check ((5,27),3597) entries=true := by
  apply check_from_cache sample ((5,27),3597) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,29),3620) entries && (sample.check ((4,30),3647) entries && (sample.check ((4,31),3640) entries && (sample.check ((4,32),3623) entries && (sample.check ((4,33),3570) entries && (sample.check ((4,34),3504) entries && (sample.check ((4,35),3400) entries && (sample.check ((4,36),3280) entries && (sample.check ((5,24),3300) entries && (sample.check ((5,25),3420) entries && (sample.check ((5,26),3510) entries && (sample.check ((5,27),3597) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N39
