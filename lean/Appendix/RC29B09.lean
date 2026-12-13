import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private def cols9_0 : List Nat := columnHints% 29 7 25
private theorem check9_0 : sample.check ((7,25),1452) entries=true := by
  apply check_from_cache sample ((7,25),1452) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 29 7 26
private theorem check9_1 : sample.check ((7,26),1392) entries=true := by
  apply check_from_cache sample ((7,26),1392) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 29 7 27
private theorem check9_2 : sample.check ((7,27),1318) entries=true := by
  apply check_from_cache sample ((7,27),1318) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 29 7 28
private theorem check9_3 : sample.check ((7,28),1210) entries=true := by
  apply check_from_cache sample ((7,28),1210) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_4 : sample.check ((8,16),1022) entries=true := by decide +kernel
private def cols9_5 : List Nat := columnHints% 29 8 17
private theorem check9_5 : sample.check ((8,17),1124) entries=true := by
  apply check_from_cache sample ((8,17),1124) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 29 8 18
private theorem check9_6 : sample.check ((8,18),1225) entries=true := by
  apply check_from_cache sample ((8,18),1225) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 29 8 19
private theorem check9_7 : sample.check ((8,19),1300) entries=true := by
  apply check_from_cache sample ((8,19),1300) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 29 8 20
private theorem check9_8 : sample.check ((8,20),1371) entries=true := by
  apply check_from_cache sample ((8,20),1371) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 29 8 21
private theorem check9_9 : sample.check ((8,21),1414) entries=true := by
  apply check_from_cache sample ((8,21),1414) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 29 8 22
private theorem check9_10 : sample.check ((8,22),1450) entries=true := by
  apply check_from_cache sample ((8,22),1450) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 29 8 23
private theorem check9_11 : sample.check ((8,23),1456) entries=true := by
  apply check_from_cache sample ((8,23),1456) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,25),1452) entries && (sample.check ((7,26),1392) entries && (sample.check ((7,27),1318) entries && (sample.check ((7,28),1210) entries && (sample.check ((8,16),1022) entries && (sample.check ((8,17),1124) entries && (sample.check ((8,18),1225) entries && (sample.check ((8,19),1300) entries && (sample.check ((8,20),1371) entries && (sample.check ((8,21),1414) entries && (sample.check ((8,22),1450) entries && (sample.check ((8,23),1456) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N29
