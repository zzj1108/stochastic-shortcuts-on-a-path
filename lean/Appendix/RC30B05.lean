import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols5_0 : List Nat := columnHints% 30 3 25
private theorem check5_0 : sample.check ((3,25),1605) entries=true := by
  apply check_from_cache sample ((3,25),1605) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 30 3 26
private theorem check5_1 : sample.check ((3,26),1562) entries=true := by
  apply check_from_cache sample ((3,26),1562) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 30 3 27
private theorem check5_2 : sample.check ((3,27),1508) entries=true := by
  apply check_from_cache sample ((3,27),1508) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 30 3 28
private theorem check5_3 : sample.check ((3,28),1424) entries=true := by
  apply check_from_cache sample ((3,28),1424) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 30 3 29
private theorem check5_4 : sample.check ((3,29),1326) entries=true := by
  apply check_from_cache sample ((3,29),1326) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 30 4 13
private theorem check5_5 : sample.check ((4,13),952) entries=true := by
  apply check_from_cache sample ((4,13),952) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 30 4 14
private theorem check5_6 : sample.check ((4,14),1070) entries=true := by
  apply check_from_cache sample ((4,14),1070) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 30 4 15
private theorem check5_7 : sample.check ((4,15),1170) entries=true := by
  apply check_from_cache sample ((4,15),1170) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 30 4 16
private theorem check5_8 : sample.check ((4,16),1275) entries=true := by
  apply check_from_cache sample ((4,16),1275) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 30 4 17
private theorem check5_9 : sample.check ((4,17),1360) entries=true := by
  apply check_from_cache sample ((4,17),1360) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 30 4 18
private theorem check5_10 : sample.check ((4,18),1447) entries=true := by
  apply check_from_cache sample ((4,18),1447) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 30 4 19
private theorem check5_11 : sample.check ((4,19),1512) entries=true := by
  apply check_from_cache sample ((4,19),1512) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,25),1605) entries && (sample.check ((3,26),1562) entries && (sample.check ((3,27),1508) entries && (sample.check ((3,28),1424) entries && (sample.check ((3,29),1326) entries && (sample.check ((4,13),952) entries && (sample.check ((4,14),1070) entries && (sample.check ((4,15),1170) entries && (sample.check ((4,16),1275) entries && (sample.check ((4,17),1360) entries && (sample.check ((4,18),1447) entries && (sample.check ((4,19),1512) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N30
