import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private def cols5_0 : List Nat := columnHints% 28 7 22
private theorem check5_0 : sample.check ((7,22),1330) entries=true := by
  apply check_from_cache sample ((7,22),1330) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 28 7 23
private theorem check5_1 : sample.check ((7,23),1328) entries=true := by
  apply check_from_cache sample ((7,23),1328) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 28 7 24
private theorem check5_2 : sample.check ((7,24),1296) entries=true := by
  apply check_from_cache sample ((7,24),1296) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 28 7 25
private theorem check5_3 : sample.check ((7,25),1252) entries=true := by
  apply check_from_cache sample ((7,25),1252) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_4 : sample.check ((7,26),1176) entries=true := by decide +kernel
private theorem check5_5 : sample.check ((8,18),1128) entries=true := by decide +kernel
private def cols5_6 : List Nat := columnHints% 28 8 19
private theorem check5_6 : sample.check ((8,19),1190) entries=true := by
  apply check_from_cache sample ((8,19),1190) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 28 8 20
private theorem check5_7 : sample.check ((8,20),1247) entries=true := by
  apply check_from_cache sample ((8,20),1247) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 28 8 21
private theorem check5_8 : sample.check ((8,21),1276) entries=true := by
  apply check_from_cache sample ((8,21),1276) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 28 8 22
private theorem check5_9 : sample.check ((8,22),1297) entries=true := by
  apply check_from_cache sample ((8,22),1297) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 28 8 23
private theorem check5_10 : sample.check ((8,23),1288) entries=true := by
  apply check_from_cache sample ((8,23),1288) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 28 8 24
private theorem check5_11 : sample.check ((8,24),1268) entries=true := by
  apply check_from_cache sample ((8,24),1268) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,22),1330) entries && (sample.check ((7,23),1328) entries && (sample.check ((7,24),1296) entries && (sample.check ((7,25),1252) entries && (sample.check ((7,26),1176) entries && (sample.check ((8,18),1128) entries && (sample.check ((8,19),1190) entries && (sample.check ((8,20),1247) entries && (sample.check ((8,21),1276) entries && (sample.check ((8,22),1297) entries && (sample.check ((8,23),1288) entries && (sample.check ((8,24),1268) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N28
