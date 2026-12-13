import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols13_0 : List Nat := columnHints% 34 9 27
private theorem check13_0 : sample.check ((9,27),2418) entries=true := by
  apply check_from_cache sample ((9,27),2418) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 34 9 28
private theorem check13_1 : sample.check ((9,28),2400) entries=true := by
  apply check_from_cache sample ((9,28),2400) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 34 9 29
private theorem check13_2 : sample.check ((9,29),2369) entries=true := by
  apply check_from_cache sample ((9,29),2369) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 34 9 30
private theorem check13_3 : sample.check ((9,30),2300) entries=true := by
  apply check_from_cache sample ((9,30),2300) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 34 9 31
private theorem check13_4 : sample.check ((9,31),2215) entries=true := by
  apply check_from_cache sample ((9,31),2215) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 34 9 32
private theorem check13_5 : sample.check ((9,32),2090) entries=true := by
  apply check_from_cache sample ((9,32),2090) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 34 9 33
private theorem check13_6 : sample.check ((9,33),1946) entries=true := by
  apply check_from_cache sample ((9,33),1946) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_7 : sample.check ((10,19),1640) entries=true := by decide +kernel
private def cols13_8 : List Nat := columnHints% 34 10 20
private theorem check13_8 : sample.check ((10,20),1800) entries=true := by
  apply check_from_cache sample ((10,20),1800) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 34 10 21
private theorem check13_9 : sample.check ((10,21),1930) entries=true := by
  apply check_from_cache sample ((10,21),1930) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 34 10 22
private theorem check13_10 : sample.check ((10,22),2057) entries=true := by
  apply check_from_cache sample ((10,22),2057) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 34 10 23
private theorem check13_11 : sample.check ((10,23),2152) entries=true := by
  apply check_from_cache sample ((10,23),2152) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,27),2418) entries && (sample.check ((9,28),2400) entries && (sample.check ((9,29),2369) entries && (sample.check ((9,30),2300) entries && (sample.check ((9,31),2215) entries && (sample.check ((9,32),2090) entries && (sample.check ((9,33),1946) entries && (sample.check ((10,19),1640) entries && (sample.check ((10,20),1800) entries && (sample.check ((10,21),1930) entries && (sample.check ((10,22),2057) entries && (sample.check ((10,23),2152) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N34
