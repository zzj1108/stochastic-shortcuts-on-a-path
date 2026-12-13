import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private def cols7_0 : List Nat := columnHints% 27 6 17
private theorem check7_0 : sample.check ((6,17),1060) entries=true := by
  apply check_from_cache sample ((6,17),1060) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 27 6 18
private theorem check7_1 : sample.check ((6,18),1123) entries=true := by
  apply check_from_cache sample ((6,18),1123) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 27 6 19
private theorem check7_2 : sample.check ((6,19),1162) entries=true := by
  apply check_from_cache sample ((6,19),1162) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 27 6 20
private theorem check7_3 : sample.check ((6,20),1196) entries=true := by
  apply check_from_cache sample ((6,20),1196) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 27 6 21
private theorem check7_4 : sample.check ((6,21),1204) entries=true := by
  apply check_from_cache sample ((6,21),1204) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 27 6 22
private theorem check7_5 : sample.check ((6,22),1204) entries=true := by
  apply check_from_cache sample ((6,22),1204) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 27 6 23
private theorem check7_6 : sample.check ((6,23),1176) entries=true := by
  apply check_from_cache sample ((6,23),1176) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 27 6 24
private theorem check7_7 : sample.check ((6,24),1137) entries=true := by
  apply check_from_cache sample ((6,24),1137) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 27 6 25
private theorem check7_8 : sample.check ((6,25),1068) entries=true := by
  apply check_from_cache sample ((6,25),1068) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 27 6 26
private theorem check7_9 : sample.check ((6,26),985) entries=true := by
  apply check_from_cache sample ((6,26),985) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 27 7 15
private theorem check7_10 : sample.check ((7,15),857) entries=true := by
  apply check_from_cache sample ((7,15),857) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 27 7 16
private theorem check7_11 : sample.check ((7,16),940) entries=true := by
  apply check_from_cache sample ((7,16),940) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,17),1060) entries && (sample.check ((6,18),1123) entries && (sample.check ((6,19),1162) entries && (sample.check ((6,20),1196) entries && (sample.check ((6,21),1204) entries && (sample.check ((6,22),1204) entries && (sample.check ((6,23),1176) entries && (sample.check ((6,24),1137) entries && (sample.check ((6,25),1068) entries && (sample.check ((6,26),985) entries && (sample.check ((7,15),857) entries && (sample.check ((7,16),940) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N27
