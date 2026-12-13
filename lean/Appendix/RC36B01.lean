import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols1_0 : List Nat := columnHints% 36 1 29
private theorem check1_0 : sample.check ((1,29),2549) entries=true := by
  apply check_from_cache sample ((1,29),2549) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 36 1 30
private theorem check1_1 : sample.check ((1,30),2520) entries=true := by
  apply check_from_cache sample ((1,30),2520) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 36 1 31
private theorem check1_2 : sample.check ((1,31),2481) entries=true := by
  apply check_from_cache sample ((1,31),2481) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 36 1 32
private theorem check1_3 : sample.check ((1,32),2410) entries=true := by
  apply check_from_cache sample ((1,32),2410) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 36 1 33
private theorem check1_4 : sample.check ((1,33),2326) entries=true := by
  apply check_from_cache sample ((1,33),2326) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 36 2 22
private theorem check1_5 : sample.check ((2,22),2379) entries=true := by
  apply check_from_cache sample ((2,22),2379) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 36 2 23
private theorem check1_6 : sample.check ((2,23),2460) entries=true := by
  apply check_from_cache sample ((2,23),2460) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 36 2 24
private theorem check1_7 : sample.check ((2,24),2541) entries=true := by
  apply check_from_cache sample ((2,24),2541) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 36 2 25
private theorem check1_8 : sample.check ((2,25),2596) entries=true := by
  apply check_from_cache sample ((2,25),2596) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 36 2 26
private theorem check1_9 : sample.check ((2,26),2648) entries=true := by
  apply check_from_cache sample ((2,26),2648) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 36 2 27
private theorem check1_10 : sample.check ((2,27),2672) entries=true := by
  apply check_from_cache sample ((2,27),2672) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 36 2 28
private theorem check1_11 : sample.check ((2,28),2690) entries=true := by
  apply check_from_cache sample ((2,28),2690) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,29),2549) entries && (sample.check ((1,30),2520) entries && (sample.check ((1,31),2481) entries && (sample.check ((1,32),2410) entries && (sample.check ((1,33),2326) entries && (sample.check ((2,22),2379) entries && (sample.check ((2,23),2460) entries && (sample.check ((2,24),2541) entries && (sample.check ((2,25),2596) entries && (sample.check ((2,26),2648) entries && (sample.check ((2,27),2672) entries && (sample.check ((2,28),2690) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N36
