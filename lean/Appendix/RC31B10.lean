import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols10_0 : List Nat := columnHints% 31 8 27
private theorem check10_0 : sample.check ((8,27),1752) entries=true := by
  apply check_from_cache sample ((8,27),1752) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 31 8 28
private theorem check10_1 : sample.check ((8,28),1689) entries=true := by
  apply check_from_cache sample ((8,28),1689) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 31 8 29
private theorem check10_2 : sample.check ((8,29),1590) entries=true := by
  apply check_from_cache sample ((8,29),1590) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 31 8 30
private theorem check10_3 : sample.check ((8,30),1474) entries=true := by
  apply check_from_cache sample ((8,30),1474) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_4 : sample.check ((9,18),1324) entries=true := by decide +kernel
private def cols10_5 : List Nat := columnHints% 31 9 19
private theorem check10_5 : sample.check ((9,19),1446) entries=true := by
  apply check_from_cache sample ((9,19),1446) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 31 9 20
private theorem check10_6 : sample.check ((9,20),1540) entries=true := by
  apply check_from_cache sample ((9,20),1540) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 31 9 21
private theorem check10_7 : sample.check ((9,21),1630) entries=true := by
  apply check_from_cache sample ((9,21),1630) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 31 9 22
private theorem check10_8 : sample.check ((9,22),1690) entries=true := by
  apply check_from_cache sample ((9,22),1690) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 31 9 23
private theorem check10_9 : sample.check ((9,23),1743) entries=true := by
  apply check_from_cache sample ((9,23),1743) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 31 9 24
private theorem check10_10 : sample.check ((9,24),1764) entries=true := by
  apply check_from_cache sample ((9,24),1764) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 31 9 25
private theorem check10_11 : sample.check ((9,25),1775) entries=true := by
  apply check_from_cache sample ((9,25),1775) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,27),1752) entries && (sample.check ((8,28),1689) entries && (sample.check ((8,29),1590) entries && (sample.check ((8,30),1474) entries && (sample.check ((9,18),1324) entries && (sample.check ((9,19),1446) entries && (sample.check ((9,20),1540) entries && (sample.check ((9,21),1630) entries && (sample.check ((9,22),1690) entries && (sample.check ((9,23),1743) entries && (sample.check ((9,24),1764) entries && (sample.check ((9,25),1775) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N31
