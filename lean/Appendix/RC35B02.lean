import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols2_0 : List Nat := columnHints% 35 2 22
private theorem check2_0 : sample.check ((2,22),2241) entries=true := by
  apply check_from_cache sample ((2,22),2241) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 35 2 23
private theorem check2_1 : sample.check ((2,23),2310) entries=true := by
  apply check_from_cache sample ((2,23),2310) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 35 2 24
private theorem check2_2 : sample.check ((2,24),2378) entries=true := by
  apply check_from_cache sample ((2,24),2378) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 35 2 25
private theorem check2_3 : sample.check ((2,25),2420) entries=true := by
  apply check_from_cache sample ((2,25),2420) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 35 2 26
private theorem check2_4 : sample.check ((2,26),2458) entries=true := by
  apply check_from_cache sample ((2,26),2458) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 35 2 27
private theorem check2_5 : sample.check ((2,27),2468) entries=true := by
  apply check_from_cache sample ((2,27),2468) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 35 2 28
private theorem check2_6 : sample.check ((2,28),2471) entries=true := by
  apply check_from_cache sample ((2,28),2471) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 35 2 29
private theorem check2_7 : sample.check ((2,29),2444) entries=true := by
  apply check_from_cache sample ((2,29),2444) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 35 2 30
private theorem check2_8 : sample.check ((2,30),2407) entries=true := by
  apply check_from_cache sample ((2,30),2407) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 35 2 31
private theorem check2_9 : sample.check ((2,31),2338) entries=true := by
  apply check_from_cache sample ((2,31),2338) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 35 2 32
private theorem check2_10 : sample.check ((2,32),2256) entries=true := by
  apply check_from_cache sample ((2,32),2256) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 35 2 33
private theorem check2_11 : sample.check ((2,33),2140) entries=true := by
  apply check_from_cache sample ((2,33),2140) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,22),2241) entries && (sample.check ((2,23),2310) entries && (sample.check ((2,24),2378) entries && (sample.check ((2,25),2420) entries && (sample.check ((2,26),2458) entries && (sample.check ((2,27),2468) entries && (sample.check ((2,28),2471) entries && (sample.check ((2,29),2444) entries && (sample.check ((2,30),2407) entries && (sample.check ((2,31),2338) entries && (sample.check ((2,32),2256) entries && (sample.check ((2,33),2140) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N35
