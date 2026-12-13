import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols6_0 : List Nat := columnHints% 31 5 20
private theorem check6_0 : sample.check ((5,20),1708) entries=true := by
  apply check_from_cache sample ((5,20),1708) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 31 5 21
private theorem check6_1 : sample.check ((5,21),1775) entries=true := by
  apply check_from_cache sample ((5,21),1775) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 31 5 22
private theorem check6_2 : sample.check ((5,22),1816) entries=true := by
  apply check_from_cache sample ((5,22),1816) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 31 5 23
private theorem check6_3 : sample.check ((5,23),1852) entries=true := by
  apply check_from_cache sample ((5,23),1852) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 31 5 24
private theorem check6_4 : sample.check ((5,24),1860) entries=true := by
  apply check_from_cache sample ((5,24),1860) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 31 5 25
private theorem check6_5 : sample.check ((5,25),1860) entries=true := by
  apply check_from_cache sample ((5,25),1860) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 31 5 26
private theorem check6_6 : sample.check ((5,26),1830) entries=true := by
  apply check_from_cache sample ((5,26),1830) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 31 5 27
private theorem check6_7 : sample.check ((5,27),1789) entries=true := by
  apply check_from_cache sample ((5,27),1789) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 31 5 28
private theorem check6_8 : sample.check ((5,28),1716) entries=true := by
  apply check_from_cache sample ((5,28),1716) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 31 5 29
private theorem check6_9 : sample.check ((5,29),1629) entries=true := by
  apply check_from_cache sample ((5,29),1629) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 31 5 30
private theorem check6_10 : sample.check ((5,30),1508) entries=true := by
  apply check_from_cache sample ((5,30),1508) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 31 6 17
private theorem check6_11 : sample.check ((6,17),1420) entries=true := by
  apply check_from_cache sample ((6,17),1420) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,20),1708) entries && (sample.check ((5,21),1775) entries && (sample.check ((5,22),1816) entries && (sample.check ((5,23),1852) entries && (sample.check ((5,24),1860) entries && (sample.check ((5,25),1860) entries && (sample.check ((5,26),1830) entries && (sample.check ((5,27),1789) entries && (sample.check ((5,28),1716) entries && (sample.check ((5,29),1629) entries && (sample.check ((5,30),1508) entries && (sample.check ((6,17),1420) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N31
