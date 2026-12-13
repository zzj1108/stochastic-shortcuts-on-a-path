import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols1_0 : List Nat := columnHints% 31 1 19
private theorem check1_0 : sample.check ((1,19),1444) entries=true := by
  apply check_from_cache sample ((1,19),1444) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 31 1 20
private theorem check1_1 : sample.check ((1,20),1500) entries=true := by
  apply check_from_cache sample ((1,20),1500) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 31 1 21
private theorem check1_2 : sample.check ((1,21),1556) entries=true := by
  apply check_from_cache sample ((1,21),1556) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 31 1 22
private theorem check1_3 : sample.check ((1,22),1590) entries=true := by
  apply check_from_cache sample ((1,22),1590) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 31 1 23
private theorem check1_4 : sample.check ((1,23),1621) entries=true := by
  apply check_from_cache sample ((1,23),1621) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 31 1 24
private theorem check1_5 : sample.check ((1,24),1628) entries=true := by
  apply check_from_cache sample ((1,24),1628) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 31 1 25
private theorem check1_6 : sample.check ((1,25),1629) entries=true := by
  apply check_from_cache sample ((1,25),1629) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 31 1 26
private theorem check1_7 : sample.check ((1,26),1604) entries=true := by
  apply check_from_cache sample ((1,26),1604) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 31 1 27
private theorem check1_8 : sample.check ((1,27),1570) entries=true := by
  apply check_from_cache sample ((1,27),1570) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 31 1 28
private theorem check1_9 : sample.check ((1,28),1508) entries=true := by
  apply check_from_cache sample ((1,28),1508) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 31 1 29
private theorem check1_10 : sample.check ((1,29),1434) entries=true := by
  apply check_from_cache sample ((1,29),1434) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 31 1 30
private theorem check1_11 : sample.check ((1,30),1330) entries=true := by
  apply check_from_cache sample ((1,30),1330) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,19),1444) entries && (sample.check ((1,20),1500) entries && (sample.check ((1,21),1556) entries && (sample.check ((1,22),1590) entries && (sample.check ((1,23),1621) entries && (sample.check ((1,24),1628) entries && (sample.check ((1,25),1629) entries && (sample.check ((1,26),1604) entries && (sample.check ((1,27),1570) entries && (sample.check ((1,28),1508) entries && (sample.check ((1,29),1434) entries && (sample.check ((1,30),1330) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N31
