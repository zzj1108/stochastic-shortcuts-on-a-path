import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols6_0 : List Nat := columnHints% 34 4 25
private theorem check6_0 : sample.check ((4,25),2400) entries=true := by
  apply check_from_cache sample ((4,25),2400) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 34 4 26
private theorem check6_1 : sample.check ((4,26),2425) entries=true := by
  apply check_from_cache sample ((4,26),2425) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 34 4 27
private theorem check6_2 : sample.check ((4,27),2420) entries=true := by
  apply check_from_cache sample ((4,27),2420) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 34 4 28
private theorem check6_3 : sample.check ((4,28),2406) entries=true := by
  apply check_from_cache sample ((4,28),2406) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 34 4 29
private theorem check6_4 : sample.check ((4,29),2360) entries=true := by
  apply check_from_cache sample ((4,29),2360) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 34 4 30
private theorem check6_5 : sample.check ((4,30),2302) entries=true := by
  apply check_from_cache sample ((4,30),2302) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 34 4 31
private theorem check6_6 : sample.check ((4,31),2210) entries=true := by
  apply check_from_cache sample ((4,31),2210) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 34 4 32
private theorem check6_7 : sample.check ((4,32),2103) entries=true := by
  apply check_from_cache sample ((4,32),2103) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 34 4 33
private theorem check6_8 : sample.check ((4,33),1960) entries=true := by
  apply check_from_cache sample ((4,33),1960) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 34 5 17
private theorem check6_9 : sample.check ((5,17),1727) entries=true := by
  apply check_from_cache sample ((5,17),1727) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 34 5 18
private theorem check6_10 : sample.check ((5,18),1852) entries=true := by
  apply check_from_cache sample ((5,18),1852) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 34 5 19
private theorem check6_11 : sample.check ((5,19),1981) entries=true := by
  apply check_from_cache sample ((5,19),1981) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,25),2400) entries && (sample.check ((4,26),2425) entries && (sample.check ((4,27),2420) entries && (sample.check ((4,28),2406) entries && (sample.check ((4,29),2360) entries && (sample.check ((4,30),2302) entries && (sample.check ((4,31),2210) entries && (sample.check ((4,32),2103) entries && (sample.check ((4,33),1960) entries && (sample.check ((5,17),1727) entries && (sample.check ((5,18),1852) entries && (sample.check ((5,19),1981) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N34
