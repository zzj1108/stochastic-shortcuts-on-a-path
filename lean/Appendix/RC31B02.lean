import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols2_0 : List Nat := columnHints% 31 2 17
private theorem check2_0 : sample.check ((2,17),1372) entries=true := by
  apply check_from_cache sample ((2,17),1372) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 31 2 18
private theorem check2_1 : sample.check ((2,18),1460) entries=true := by
  apply check_from_cache sample ((2,18),1460) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 31 2 19
private theorem check2_2 : sample.check ((2,19),1528) entries=true := by
  apply check_from_cache sample ((2,19),1528) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 31 2 20
private theorem check2_3 : sample.check ((2,20),1597) entries=true := by
  apply check_from_cache sample ((2,20),1597) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 31 2 21
private theorem check2_4 : sample.check ((2,21),1644) entries=true := by
  apply check_from_cache sample ((2,21),1644) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 31 2 22
private theorem check2_5 : sample.check ((2,22),1689) entries=true := by
  apply check_from_cache sample ((2,22),1689) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 31 2 23
private theorem check2_6 : sample.check ((2,23),1710) entries=true := by
  apply check_from_cache sample ((2,23),1710) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 31 2 24
private theorem check2_7 : sample.check ((2,24),1726) entries=true := by
  apply check_from_cache sample ((2,24),1726) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 31 2 25
private theorem check2_8 : sample.check ((2,25),1716) entries=true := by
  apply check_from_cache sample ((2,25),1716) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 31 2 26
private theorem check2_9 : sample.check ((2,26),1698) entries=true := by
  apply check_from_cache sample ((2,26),1698) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 31 2 27
private theorem check2_10 : sample.check ((2,27),1652) entries=true := by
  apply check_from_cache sample ((2,27),1652) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 31 2 28
private theorem check2_11 : sample.check ((2,28),1595) entries=true := by
  apply check_from_cache sample ((2,28),1595) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,17),1372) entries && (sample.check ((2,18),1460) entries && (sample.check ((2,19),1528) entries && (sample.check ((2,20),1597) entries && (sample.check ((2,21),1644) entries && (sample.check ((2,22),1689) entries && (sample.check ((2,23),1710) entries && (sample.check ((2,24),1726) entries && (sample.check ((2,25),1716) entries && (sample.check ((2,26),1698) entries && (sample.check ((2,27),1652) entries && (sample.check ((2,28),1595) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N31
