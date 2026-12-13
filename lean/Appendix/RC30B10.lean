import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols10_0 : List Nat := columnHints% 30 7 19
private theorem check10_0 : sample.check ((7,19),1473) entries=true := by
  apply check_from_cache sample ((7,19),1473) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 30 7 20
private theorem check10_1 : sample.check ((7,20),1540) entries=true := by
  apply check_from_cache sample ((7,20),1540) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 30 7 21
private theorem check10_2 : sample.check ((7,21),1603) entries=true := by
  apply check_from_cache sample ((7,21),1603) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 30 7 22
private theorem check10_3 : sample.check ((7,22),1638) entries=true := by
  apply check_from_cache sample ((7,22),1638) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 30 7 23
private theorem check10_4 : sample.check ((7,23),1666) entries=true := by
  apply check_from_cache sample ((7,23),1666) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 30 7 24
private theorem check10_5 : sample.check ((7,24),1664) entries=true := by
  apply check_from_cache sample ((7,24),1664) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 30 7 25
private theorem check10_6 : sample.check ((7,25),1652) entries=true := by
  apply check_from_cache sample ((7,25),1652) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 30 7 26
private theorem check10_7 : sample.check ((7,26),1608) entries=true := by
  apply check_from_cache sample ((7,26),1608) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 30 7 27
private theorem check10_8 : sample.check ((7,27),1551) entries=true := by
  apply check_from_cache sample ((7,27),1551) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 30 7 28
private theorem check10_9 : sample.check ((7,28),1460) entries=true := by
  apply check_from_cache sample ((7,28),1460) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 30 7 29
private theorem check10_10 : sample.check ((7,29),1353) entries=true := by
  apply check_from_cache sample ((7,29),1353) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 30 8 15
private theorem check10_11 : sample.check ((8,15),956) entries=true := by
  apply check_from_cache sample ((8,15),956) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,19),1473) entries && (sample.check ((7,20),1540) entries && (sample.check ((7,21),1603) entries && (sample.check ((7,22),1638) entries && (sample.check ((7,23),1666) entries && (sample.check ((7,24),1664) entries && (sample.check ((7,25),1652) entries && (sample.check ((7,26),1608) entries && (sample.check ((7,27),1551) entries && (sample.check ((7,28),1460) entries && (sample.check ((7,29),1353) entries && (sample.check ((8,15),956) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N30
