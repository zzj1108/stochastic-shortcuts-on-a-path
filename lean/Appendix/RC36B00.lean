import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols0_0 : List Nat := columnHints% 36 0 26
private theorem check0_0 : sample.check ((0,26),2340) entries=true := by
  apply check_from_cache sample ((0,26),2340) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 36 0 27
private theorem check0_1 : sample.check ((0,27),2366) entries=true := by
  apply check_from_cache sample ((0,27),2366) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 36 0 28
private theorem check0_2 : sample.check ((0,28),2387) entries=true := by
  apply check_from_cache sample ((0,28),2387) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 36 0 29
private theorem check0_3 : sample.check ((0,29),2380) entries=true := by
  apply check_from_cache sample ((0,29),2380) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 36 0 30
private theorem check0_4 : sample.check ((0,30),2365) entries=true := by
  apply check_from_cache sample ((0,30),2365) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 36 0 31
private theorem check0_5 : sample.check ((0,31),2320) entries=true := by
  apply check_from_cache sample ((0,31),2320) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 36 1 23
private theorem check0_6 : sample.check ((1,23),2331) entries=true := by
  apply check_from_cache sample ((1,23),2331) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 36 1 24
private theorem check0_7 : sample.check ((1,24),2398) entries=true := by
  apply check_from_cache sample ((1,24),2398) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 36 1 25
private theorem check0_8 : sample.check ((1,25),2464) entries=true := by
  apply check_from_cache sample ((1,25),2464) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 36 1 26
private theorem check0_9 : sample.check ((1,26),2504) entries=true := by
  apply check_from_cache sample ((1,26),2504) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 36 1 27
private theorem check0_10 : sample.check ((1,27),2540) entries=true := by
  apply check_from_cache sample ((1,27),2540) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 36 1 28
private theorem check0_11 : sample.check ((1,28),2548) entries=true := by
  apply check_from_cache sample ((1,28),2548) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,26),2340) entries && (sample.check ((0,27),2366) entries && (sample.check ((0,28),2387) entries && (sample.check ((0,29),2380) entries && (sample.check ((0,30),2365) entries && (sample.check ((0,31),2320) entries && (sample.check ((1,23),2331) entries && (sample.check ((1,24),2398) entries && (sample.check ((1,25),2464) entries && (sample.check ((1,26),2504) entries && (sample.check ((1,27),2540) entries && (sample.check ((1,28),2548) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N36
