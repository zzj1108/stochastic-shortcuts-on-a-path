import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols2_0 : List Nat := columnHints% 30 1 23
private theorem check2_0 : sample.check ((1,23),1479) entries=true := by
  apply check_from_cache sample ((1,23),1479) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 30 1 24
private theorem check2_1 : sample.check ((1,24),1474) entries=true := by
  apply check_from_cache sample ((1,24),1474) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 30 1 25
private theorem check2_2 : sample.check ((1,25),1462) entries=true := by
  apply check_from_cache sample ((1,25),1462) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 30 1 26
private theorem check2_3 : sample.check ((1,26),1424) entries=true := by
  apply check_from_cache sample ((1,26),1424) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 30 1 27
private theorem check2_4 : sample.check ((1,27),1376) entries=true := by
  apply check_from_cache sample ((1,27),1376) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 30 1 28
private theorem check2_5 : sample.check ((1,28),1300) entries=true := by
  apply check_from_cache sample ((1,28),1300) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 30 1 29
private theorem check2_6 : sample.check ((1,29),1211) entries=true := by
  apply check_from_cache sample ((1,29),1211) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 30 2 13
private theorem check2_7 : sample.check ((2,13),930) entries=true := by
  apply check_from_cache sample ((2,13),930) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 30 2 14
private theorem check2_8 : sample.check ((2,14),1033) entries=true := by
  apply check_from_cache sample ((2,14),1033) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 30 2 15
private theorem check2_9 : sample.check ((2,15),1120) entries=true := by
  apply check_from_cache sample ((2,15),1120) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 30 2 16
private theorem check2_10 : sample.check ((2,16),1213) entries=true := by
  apply check_from_cache sample ((2,16),1213) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 30 2 17
private theorem check2_11 : sample.check ((2,17),1288) entries=true := by
  apply check_from_cache sample ((2,17),1288) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,23),1479) entries && (sample.check ((1,24),1474) entries && (sample.check ((1,25),1462) entries && (sample.check ((1,26),1424) entries && (sample.check ((1,27),1376) entries && (sample.check ((1,28),1300) entries && (sample.check ((1,29),1211) entries && (sample.check ((2,13),930) entries && (sample.check ((2,14),1033) entries && (sample.check ((2,15),1120) entries && (sample.check ((2,16),1213) entries && (sample.check ((2,17),1288) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N30
