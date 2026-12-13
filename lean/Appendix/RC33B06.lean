import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols6_0 : List Nat := columnHints% 33 5 20
private theorem check6_0 : sample.check ((5,20),1960) entries=true := by
  apply check_from_cache sample ((5,20),1960) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 33 5 21
private theorem check6_1 : sample.check ((5,21),2053) entries=true := by
  apply check_from_cache sample ((5,21),2053) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 33 5 22
private theorem check6_2 : sample.check ((5,22),2120) entries=true := by
  apply check_from_cache sample ((5,22),2120) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 33 5 23
private theorem check6_3 : sample.check ((5,23),2184) entries=true := by
  apply check_from_cache sample ((5,23),2184) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 33 5 24
private theorem check6_4 : sample.check ((5,24),2220) entries=true := by
  apply check_from_cache sample ((5,24),2220) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 33 5 25
private theorem check6_5 : sample.check ((5,25),2250) entries=true := by
  apply check_from_cache sample ((5,25),2250) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 33 5 26
private theorem check6_6 : sample.check ((5,26),2250) entries=true := by
  apply check_from_cache sample ((5,26),2250) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 33 5 27
private theorem check6_7 : sample.check ((5,27),2241) entries=true := by
  apply check_from_cache sample ((5,27),2241) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 33 5 28
private theorem check6_8 : sample.check ((5,28),2200) entries=true := by
  apply check_from_cache sample ((5,28),2200) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 33 5 29
private theorem check6_9 : sample.check ((5,29),2147) entries=true := by
  apply check_from_cache sample ((5,29),2147) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 33 5 30
private theorem check6_10 : sample.check ((5,30),2060) entries=true := by
  apply check_from_cache sample ((5,30),2060) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 33 5 31
private theorem check6_11 : sample.check ((5,31),1958) entries=true := by
  apply check_from_cache sample ((5,31),1958) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,20),1960) entries && (sample.check ((5,21),2053) entries && (sample.check ((5,22),2120) entries && (sample.check ((5,23),2184) entries && (sample.check ((5,24),2220) entries && (sample.check ((5,25),2250) entries && (sample.check ((5,26),2250) entries && (sample.check ((5,27),2241) entries && (sample.check ((5,28),2200) entries && (sample.check ((5,29),2147) entries && (sample.check ((5,30),2060) entries && (sample.check ((5,31),1958) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N33
