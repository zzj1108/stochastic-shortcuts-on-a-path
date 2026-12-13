import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private def cols3_0 : List Nat := columnHints% 29 2 25
private theorem check3_0 : sample.check ((2,25),1364) entries=true := by
  apply check_from_cache sample ((2,25),1364) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 29 2 26
private theorem check3_1 : sample.check ((2,26),1318) entries=true := by
  apply check_from_cache sample ((2,26),1318) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 29 2 27
private theorem check3_2 : sample.check ((2,27),1244) entries=true := by
  apply check_from_cache sample ((2,27),1244) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 29 2 28
private theorem check3_3 : sample.check ((2,28),1157) entries=true := by
  apply check_from_cache sample ((2,28),1157) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 29 3 14
private theorem check3_4 : sample.check ((3,14),1000) entries=true := by
  apply check_from_cache sample ((3,14),1000) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 29 3 15
private theorem check3_5 : sample.check ((3,15),1096) entries=true := by
  apply check_from_cache sample ((3,15),1096) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 29 3 16
private theorem check3_6 : sample.check ((3,16),1174) entries=true := by
  apply check_from_cache sample ((3,16),1174) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 29 3 17
private theorem check3_7 : sample.check ((3,17),1255) entries=true := by
  apply check_from_cache sample ((3,17),1255) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 29 3 18
private theorem check3_8 : sample.check ((3,18),1316) entries=true := by
  apply check_from_cache sample ((3,18),1316) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 29 3 19
private theorem check3_9 : sample.check ((3,19),1377) entries=true := by
  apply check_from_cache sample ((3,19),1377) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 29 3 20
private theorem check3_10 : sample.check ((3,20),1416) entries=true := by
  apply check_from_cache sample ((3,20),1416) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 29 3 21
private theorem check3_11 : sample.check ((3,21),1452) entries=true := by
  apply check_from_cache sample ((3,21),1452) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,25),1364) entries && (sample.check ((2,26),1318) entries && (sample.check ((2,27),1244) entries && (sample.check ((2,28),1157) entries && (sample.check ((3,14),1000) entries && (sample.check ((3,15),1096) entries && (sample.check ((3,16),1174) entries && (sample.check ((3,17),1255) entries && (sample.check ((3,18),1316) entries && (sample.check ((3,19),1377) entries && (sample.check ((3,20),1416) entries && (sample.check ((3,21),1452) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N29
