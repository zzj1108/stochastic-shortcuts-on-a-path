import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private def cols2_0 : List Nat := columnHints% 17 2 6
private theorem check2_0 : sample.check ((2,6),113) entries=true := by
  apply check_from_cache sample ((2,6),113) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 17 2 7
private theorem check2_1 : sample.check ((2,7),146) entries=true := by
  apply check_from_cache sample ((2,7),146) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 17 2 8
private theorem check2_2 : sample.check ((2,8),184) entries=true := by
  apply check_from_cache sample ((2,8),184) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 17 2 9
private theorem check2_3 : sample.check ((2,9),212) entries=true := by
  apply check_from_cache sample ((2,9),212) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 17 2 10
private theorem check2_4 : sample.check ((2,10),242) entries=true := by
  apply check_from_cache sample ((2,10),242) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 17 2 11
private theorem check2_5 : sample.check ((2,11),260) entries=true := by
  apply check_from_cache sample ((2,11),260) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 17 2 12
private theorem check2_6 : sample.check ((2,12),277) entries=true := by
  apply check_from_cache sample ((2,12),277) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 17 2 13
private theorem check2_7 : sample.check ((2,13),280) entries=true := by
  apply check_from_cache sample ((2,13),280) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 17 2 14
private theorem check2_8 : sample.check ((2,14),279) entries=true := by
  apply check_from_cache sample ((2,14),279) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 17 2 15
private theorem check2_9 : sample.check ((2,15),262) entries=true := by
  apply check_from_cache sample ((2,15),262) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 17 2 16
private theorem check2_10 : sample.check ((2,16),238) entries=true := by
  apply check_from_cache sample ((2,16),238) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 17 3 6
private theorem check2_11 : sample.check ((3,6),88) entries=true := by
  apply check_from_cache sample ((3,6),88) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,6),113) entries && (sample.check ((2,7),146) entries && (sample.check ((2,8),184) entries && (sample.check ((2,9),212) entries && (sample.check ((2,10),242) entries && (sample.check ((2,11),260) entries && (sample.check ((2,12),277) entries && (sample.check ((2,13),280) entries && (sample.check ((2,14),279) entries && (sample.check ((2,15),262) entries && (sample.check ((2,16),238) entries && (sample.check ((3,6),88) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N17
