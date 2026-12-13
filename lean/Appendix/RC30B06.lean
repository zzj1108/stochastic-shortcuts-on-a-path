import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols6_0 : List Nat := columnHints% 30 4 20
private theorem check6_0 : sample.check ((4,20),1576) entries=true := by
  apply check_from_cache sample ((4,20),1576) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 30 4 21
private theorem check6_1 : sample.check ((4,21),1616) entries=true := by
  apply check_from_cache sample ((4,21),1616) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 30 4 22
private theorem check6_2 : sample.check ((4,22),1652) entries=true := by
  apply check_from_cache sample ((4,22),1652) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 30 4 23
private theorem check6_3 : sample.check ((4,23),1662) entries=true := by
  apply check_from_cache sample ((4,23),1662) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 30 4 24
private theorem check6_4 : sample.check ((4,24),1665) entries=true := by
  apply check_from_cache sample ((4,24),1665) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 30 4 25
private theorem check6_5 : sample.check ((4,25),1640) entries=true := by
  apply check_from_cache sample ((4,25),1640) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 30 4 26
private theorem check6_6 : sample.check ((4,26),1605) entries=true := by
  apply check_from_cache sample ((4,26),1605) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 30 4 27
private theorem check6_7 : sample.check ((4,27),1540) entries=true := by
  apply check_from_cache sample ((4,27),1540) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 30 4 28
private theorem check6_8 : sample.check ((4,28),1462) entries=true := by
  apply check_from_cache sample ((4,28),1462) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 30 4 29
private theorem check6_9 : sample.check ((4,29),1352) entries=true := by
  apply check_from_cache sample ((4,29),1352) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 30 5 13
private theorem check6_10 : sample.check ((5,13),926) entries=true := by
  apply check_from_cache sample ((5,13),926) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 30 5 14
private theorem check6_11 : sample.check ((5,14),1040) entries=true := by
  apply check_from_cache sample ((5,14),1040) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,20),1576) entries && (sample.check ((4,21),1616) entries && (sample.check ((4,22),1652) entries && (sample.check ((4,23),1662) entries && (sample.check ((4,24),1665) entries && (sample.check ((4,25),1640) entries && (sample.check ((4,26),1605) entries && (sample.check ((4,27),1540) entries && (sample.check ((4,28),1462) entries && (sample.check ((4,29),1352) entries && (sample.check ((5,13),926) entries && (sample.check ((5,14),1040) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N30
