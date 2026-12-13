import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols3_0 : List Nat := columnHints% 30 2 18
private theorem check3_0 : sample.check ((2,18),1366) entries=true := by
  apply check_from_cache sample ((2,18),1366) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 30 2 19
private theorem check3_1 : sample.check ((2,19),1424) entries=true := by
  apply check_from_cache sample ((2,19),1424) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 30 2 20
private theorem check3_2 : sample.check ((2,20),1482) entries=true := by
  apply check_from_cache sample ((2,20),1482) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 30 2 21
private theorem check3_3 : sample.check ((2,21),1518) entries=true := by
  apply check_from_cache sample ((2,21),1518) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 30 2 22
private theorem check3_4 : sample.check ((2,22),1551) entries=true := by
  apply check_from_cache sample ((2,22),1551) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 30 2 23
private theorem check3_5 : sample.check ((2,23),1560) entries=true := by
  apply check_from_cache sample ((2,23),1560) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 30 2 24
private theorem check3_6 : sample.check ((2,24),1563) entries=true := by
  apply check_from_cache sample ((2,24),1563) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 30 2 25
private theorem check3_7 : sample.check ((2,25),1540) entries=true := by
  apply check_from_cache sample ((2,25),1540) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 30 2 26
private theorem check3_8 : sample.check ((2,26),1508) entries=true := by
  apply check_from_cache sample ((2,26),1508) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 30 2 27
private theorem check3_9 : sample.check ((2,27),1448) entries=true := by
  apply check_from_cache sample ((2,27),1448) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 30 2 28
private theorem check3_10 : sample.check ((2,28),1376) entries=true := by
  apply check_from_cache sample ((2,28),1376) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 30 2 29
private theorem check3_11 : sample.check ((2,29),1274) entries=true := by
  apply check_from_cache sample ((2,29),1274) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,18),1366) entries && (sample.check ((2,19),1424) entries && (sample.check ((2,20),1482) entries && (sample.check ((2,21),1518) entries && (sample.check ((2,22),1551) entries && (sample.check ((2,23),1560) entries && (sample.check ((2,24),1563) entries && (sample.check ((2,25),1540) entries && (sample.check ((2,26),1508) entries && (sample.check ((2,27),1448) entries && (sample.check ((2,28),1376) entries && (sample.check ((2,29),1274) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N30
