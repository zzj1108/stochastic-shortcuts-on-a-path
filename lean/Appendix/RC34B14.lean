import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols14_0 : List Nat := columnHints% 34 10 24
private theorem check14_0 : sample.check ((10,24),2241) entries=true := by
  apply check_from_cache sample ((10,24),2241) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 34 10 25
private theorem check14_1 : sample.check ((10,25),2296) entries=true := by
  apply check_from_cache sample ((10,25),2296) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 34 10 26
private theorem check14_2 : sample.check ((10,26),2342) entries=true := by
  apply check_from_cache sample ((10,26),2342) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 34 10 27
private theorem check14_3 : sample.check ((10,27),2352) entries=true := by
  apply check_from_cache sample ((10,27),2352) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 34 10 28
private theorem check14_4 : sample.check ((10,28),2350) entries=true := by
  apply check_from_cache sample ((10,28),2350) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 34 10 29
private theorem check14_5 : sample.check ((10,29),2310) entries=true := by
  apply check_from_cache sample ((10,29),2310) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 34 10 30
private theorem check14_6 : sample.check ((10,30),2255) entries=true := by
  apply check_from_cache sample ((10,30),2255) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 34 10 31
private theorem check14_7 : sample.check ((10,31),2160) entries=true := by
  apply check_from_cache sample ((10,31),2160) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 34 10 32
private theorem check14_8 : sample.check ((10,32),2047) entries=true := by
  apply check_from_cache sample ((10,32),2047) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 34 10 33
private theorem check14_9 : sample.check ((10,33),1892) entries=true := by
  apply check_from_cache sample ((10,33),1892) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_10 : sample.check ((11,20),1664) entries=true := by decide +kernel
private def cols14_11 : List Nat := columnHints% 34 11 21
private theorem check14_11 : sample.check ((11,21),1818) entries=true := by
  apply check_from_cache sample ((11,21),1818) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,24),2241) entries && (sample.check ((10,25),2296) entries && (sample.check ((10,26),2342) entries && (sample.check ((10,27),2352) entries && (sample.check ((10,28),2350) entries && (sample.check ((10,29),2310) entries && (sample.check ((10,30),2255) entries && (sample.check ((10,31),2160) entries && (sample.check ((10,32),2047) entries && (sample.check ((10,33),1892) entries && (sample.check ((11,20),1664) entries && (sample.check ((11,21),1818) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N34
