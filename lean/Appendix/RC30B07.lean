import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols7_0 : List Nat := columnHints% 30 5 15
private theorem check7_0 : sample.check ((5,15),1160) entries=true := by
  apply check_from_cache sample ((5,15),1160) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 30 5 16
private theorem check7_1 : sample.check ((5,16),1260) entries=true := by
  apply check_from_cache sample ((5,16),1260) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 30 5 17
private theorem check7_2 : sample.check ((5,17),1363) entries=true := by
  apply check_from_cache sample ((5,17),1363) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 30 5 18
private theorem check7_3 : sample.check ((5,18),1444) entries=true := by
  apply check_from_cache sample ((5,18),1444) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 30 5 19
private theorem check7_4 : sample.check ((5,19),1525) entries=true := by
  apply check_from_cache sample ((5,19),1525) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 30 5 20
private theorem check7_5 : sample.check ((5,20),1582) entries=true := by
  apply check_from_cache sample ((5,20),1582) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 30 5 21
private theorem check7_6 : sample.check ((5,21),1636) entries=true := by
  apply check_from_cache sample ((5,21),1636) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 30 5 22
private theorem check7_7 : sample.check ((5,22),1664) entries=true := by
  apply check_from_cache sample ((5,22),1664) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 30 5 23
private theorem check7_8 : sample.check ((5,23),1686) entries=true := by
  apply check_from_cache sample ((5,23),1686) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 30 5 24
private theorem check7_9 : sample.check ((5,24),1680) entries=true := by
  apply check_from_cache sample ((5,24),1680) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 30 5 25
private theorem check7_10 : sample.check ((5,25),1665) entries=true := by
  apply check_from_cache sample ((5,25),1665) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 30 5 26
private theorem check7_11 : sample.check ((5,26),1620) entries=true := by
  apply check_from_cache sample ((5,26),1620) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,15),1160) entries && (sample.check ((5,16),1260) entries && (sample.check ((5,17),1363) entries && (sample.check ((5,18),1444) entries && (sample.check ((5,19),1525) entries && (sample.check ((5,20),1582) entries && (sample.check ((5,21),1636) entries && (sample.check ((5,22),1664) entries && (sample.check ((5,23),1686) entries && (sample.check ((5,24),1680) entries && (sample.check ((5,25),1665) entries && (sample.check ((5,26),1620) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N30
