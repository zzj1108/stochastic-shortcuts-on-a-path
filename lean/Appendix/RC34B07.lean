import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols7_0 : List Nat := columnHints% 34 5 20
private theorem check7_0 : sample.check ((5,20),2086) entries=true := by
  apply check_from_cache sample ((5,20),2086) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 34 5 21
private theorem check7_1 : sample.check ((5,21),2192) entries=true := by
  apply check_from_cache sample ((5,21),2192) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 34 5 22
private theorem check7_2 : sample.check ((5,22),2272) entries=true := by
  apply check_from_cache sample ((5,22),2272) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 34 5 23
private theorem check7_3 : sample.check ((5,23),2350) entries=true := by
  apply check_from_cache sample ((5,23),2350) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 34 5 24
private theorem check7_4 : sample.check ((5,24),2400) entries=true := by
  apply check_from_cache sample ((5,24),2400) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 34 5 25
private theorem check7_5 : sample.check ((5,25),2445) entries=true := by
  apply check_from_cache sample ((5,25),2445) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 34 5 26
private theorem check7_6 : sample.check ((5,26),2460) entries=true := by
  apply check_from_cache sample ((5,26),2460) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 34 5 27
private theorem check7_7 : sample.check ((5,27),2467) entries=true := by
  apply check_from_cache sample ((5,27),2467) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 34 5 28
private theorem check7_8 : sample.check ((5,28),2442) entries=true := by
  apply check_from_cache sample ((5,28),2442) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 34 5 29
private theorem check7_9 : sample.check ((5,29),2406) entries=true := by
  apply check_from_cache sample ((5,29),2406) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 34 5 30
private theorem check7_10 : sample.check ((5,30),2336) entries=true := by
  apply check_from_cache sample ((5,30),2336) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 34 5 31
private theorem check7_11 : sample.check ((5,31),2252) entries=true := by
  apply check_from_cache sample ((5,31),2252) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,20),2086) entries && (sample.check ((5,21),2192) entries && (sample.check ((5,22),2272) entries && (sample.check ((5,23),2350) entries && (sample.check ((5,24),2400) entries && (sample.check ((5,25),2445) entries && (sample.check ((5,26),2460) entries && (sample.check ((5,27),2467) entries && (sample.check ((5,28),2442) entries && (sample.check ((5,29),2406) entries && (sample.check ((5,30),2336) entries && (sample.check ((5,31),2252) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N34
