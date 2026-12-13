import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols2_0 : List Nat := columnHints% 45 4 38
private theorem check2_0 : sample.check ((4,38),5467) entries=true := by
  apply check_from_cache sample ((4,38),5467) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 45 4 39
private theorem check2_1 : sample.check ((4,39),5372) entries=true := by
  apply check_from_cache sample ((4,39),5372) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 45 4 40
private theorem check2_2 : sample.check ((4,40),5261) entries=true := by
  apply check_from_cache sample ((4,40),5261) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 45 5 29
private theorem check2_3 : sample.check ((5,29),5255) entries=true := by
  apply check_from_cache sample ((5,29),5255) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 45 5 30
private theorem check2_4 : sample.check ((5,30),5372) entries=true := by
  apply check_from_cache sample ((5,30),5372) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 45 5 31
private theorem check2_5 : sample.check ((5,31),5486) entries=true := by
  apply check_from_cache sample ((5,31),5486) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 45 5 32
private theorem check2_6 : sample.check ((5,32),5564) entries=true := by
  apply check_from_cache sample ((5,32),5564) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 45 5 33
private theorem check2_7 : sample.check ((5,33),5636) entries=true := by
  apply check_from_cache sample ((5,33),5636) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 45 5 34
private theorem check2_8 : sample.check ((5,34),5670) entries=true := by
  apply check_from_cache sample ((5,34),5670) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 45 5 35
private theorem check2_9 : sample.check ((5,35),5695) entries=true := by
  apply check_from_cache sample ((5,35),5695) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 45 5 36
private theorem check2_10 : sample.check ((5,36),5680) entries=true := by
  apply check_from_cache sample ((5,36),5680) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 45 5 37
private theorem check2_11 : sample.check ((5,37),5653) entries=true := by
  apply check_from_cache sample ((5,37),5653) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,38),5467) entries && (sample.check ((4,39),5372) entries && (sample.check ((4,40),5261) entries && (sample.check ((5,29),5255) entries && (sample.check ((5,30),5372) entries && (sample.check ((5,31),5486) entries && (sample.check ((5,32),5564) entries && (sample.check ((5,33),5636) entries && (sample.check ((5,34),5670) entries && (sample.check ((5,35),5695) entries && (sample.check ((5,36),5680) entries && (sample.check ((5,37),5653) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N45
