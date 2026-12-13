import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private def cols1_0 : List Nat := columnHints% 28 2 23
private theorem check1_0 : sample.check ((2,23),1260) entries=true := by
  apply check_from_cache sample ((2,23),1260) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 28 2 24
private theorem check1_1 : sample.check ((2,24),1237) entries=true := by
  apply check_from_cache sample ((2,24),1237) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 28 2 25
private theorem check1_2 : sample.check ((2,25),1188) entries=true := by
  apply check_from_cache sample ((2,25),1188) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 28 2 26
private theorem check1_3 : sample.check ((2,26),1128) entries=true := by
  apply check_from_cache sample ((2,26),1128) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 28 3 17
private theorem check1_4 : sample.check ((3,17),1167) entries=true := by
  apply check_from_cache sample ((3,17),1167) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 28 3 18
private theorem check1_5 : sample.check ((3,18),1218) entries=true := by
  apply check_from_cache sample ((3,18),1218) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 28 3 19
private theorem check1_6 : sample.check ((3,19),1268) entries=true := by
  apply check_from_cache sample ((3,19),1268) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 28 3 20
private theorem check1_7 : sample.check ((3,20),1296) entries=true := by
  apply check_from_cache sample ((3,20),1296) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 28 3 21
private theorem check1_8 : sample.check ((3,21),1320) entries=true := by
  apply check_from_cache sample ((3,21),1320) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 28 3 22
private theorem check1_9 : sample.check ((3,22),1320) entries=true := by
  apply check_from_cache sample ((3,22),1320) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 28 3 23
private theorem check1_10 : sample.check ((3,23),1313) entries=true := by
  apply check_from_cache sample ((3,23),1313) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 28 3 24
private theorem check1_11 : sample.check ((3,24),1280) entries=true := by
  apply check_from_cache sample ((3,24),1280) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,23),1260) entries && (sample.check ((2,24),1237) entries && (sample.check ((2,25),1188) entries && (sample.check ((2,26),1128) entries && (sample.check ((3,17),1167) entries && (sample.check ((3,18),1218) entries && (sample.check ((3,19),1268) entries && (sample.check ((3,20),1296) entries && (sample.check ((3,21),1320) entries && (sample.check ((3,22),1320) entries && (sample.check ((3,23),1313) entries && (sample.check ((3,24),1280) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N28
