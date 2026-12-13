import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols4_0 : List Nat := columnHints% 30 3 13
private theorem check4_0 : sample.check ((3,13),962) entries=true := by
  apply check_from_cache sample ((3,13),962) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 30 3 14
private theorem check4_1 : sample.check ((3,14),1060) entries=true := by
  apply check_from_cache sample ((3,14),1060) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 30 3 15
private theorem check4_2 : sample.check ((3,15),1165) entries=true := by
  apply check_from_cache sample ((3,15),1165) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 30 3 16
private theorem check4_3 : sample.check ((3,16),1252) entries=true := by
  apply check_from_cache sample ((3,16),1252) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 30 3 17
private theorem check4_4 : sample.check ((3,17),1343) entries=true := by
  apply check_from_cache sample ((3,17),1343) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 30 3 18
private theorem check4_5 : sample.check ((3,18),1414) entries=true := by
  apply check_from_cache sample ((3,18),1414) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 30 3 19
private theorem check4_6 : sample.check ((3,19),1486) entries=true := by
  apply check_from_cache sample ((3,19),1486) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 30 3 20
private theorem check4_7 : sample.check ((3,20),1536) entries=true := by
  apply check_from_cache sample ((3,20),1536) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 30 3 21
private theorem check4_8 : sample.check ((3,21),1584) entries=true := by
  apply check_from_cache sample ((3,21),1584) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 30 3 22
private theorem check4_9 : sample.check ((3,22),1608) entries=true := by
  apply check_from_cache sample ((3,22),1608) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 30 3 23
private theorem check4_10 : sample.check ((3,23),1627) entries=true := by
  apply check_from_cache sample ((3,23),1627) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 30 3 24
private theorem check4_11 : sample.check ((3,24),1620) entries=true := by
  apply check_from_cache sample ((3,24),1620) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,13),962) entries && (sample.check ((3,14),1060) entries && (sample.check ((3,15),1165) entries && (sample.check ((3,16),1252) entries && (sample.check ((3,17),1343) entries && (sample.check ((3,18),1414) entries && (sample.check ((3,19),1486) entries && (sample.check ((3,20),1536) entries && (sample.check ((3,21),1584) entries && (sample.check ((3,22),1608) entries && (sample.check ((3,23),1627) entries && (sample.check ((3,24),1620) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N30
