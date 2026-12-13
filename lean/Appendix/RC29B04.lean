import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private def cols4_0 : List Nat := columnHints% 29 3 22
private theorem check4_0 : sample.check ((3,22),1464) entries=true := by
  apply check_from_cache sample ((3,22),1464) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 29 3 23
private theorem check4_1 : sample.check ((3,23),1470) entries=true := by
  apply check_from_cache sample ((3,23),1470) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 29 3 24
private theorem check4_2 : sample.check ((3,24),1450) entries=true := by
  apply check_from_cache sample ((3,24),1450) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 29 3 25
private theorem check4_3 : sample.check ((3,25),1421) entries=true := by
  apply check_from_cache sample ((3,25),1421) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 29 3 26
private theorem check4_4 : sample.check ((3,26),1364) entries=true := by
  apply check_from_cache sample ((3,26),1364) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 29 3 27
private theorem check4_5 : sample.check ((3,27),1295) entries=true := by
  apply check_from_cache sample ((3,27),1295) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 29 3 28
private theorem check4_6 : sample.check ((3,28),1196) entries=true := by
  apply check_from_cache sample ((3,28),1196) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 29 4 14
private theorem check4_7 : sample.check ((4,14),1009) entries=true := by
  apply check_from_cache sample ((4,14),1009) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 29 4 15
private theorem check4_8 : sample.check ((4,15),1100) entries=true := by
  apply check_from_cache sample ((4,15),1100) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 29 4 16
private theorem check4_9 : sample.check ((4,16),1195) entries=true := by
  apply check_from_cache sample ((4,16),1195) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 29 4 17
private theorem check4_10 : sample.check ((4,17),1270) entries=true := by
  apply check_from_cache sample ((4,17),1270) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 29 4 18
private theorem check4_11 : sample.check ((4,18),1346) entries=true := by
  apply check_from_cache sample ((4,18),1346) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,22),1464) entries && (sample.check ((3,23),1470) entries && (sample.check ((3,24),1450) entries && (sample.check ((3,25),1421) entries && (sample.check ((3,26),1364) entries && (sample.check ((3,27),1295) entries && (sample.check ((3,28),1196) entries && (sample.check ((4,14),1009) entries && (sample.check ((4,15),1100) entries && (sample.check ((4,16),1195) entries && (sample.check ((4,17),1270) entries && (sample.check ((4,18),1346) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N29
