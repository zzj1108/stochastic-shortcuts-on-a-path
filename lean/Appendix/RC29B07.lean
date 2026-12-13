import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private def cols7_0 : List Nat := columnHints% 29 6 15
private theorem check7_0 : sample.check ((6,15),1044) entries=true := by
  apply check_from_cache sample ((6,15),1044) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 29 6 16
private theorem check7_1 : sample.check ((6,16),1153) entries=true := by
  apply check_from_cache sample ((6,16),1153) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 29 6 17
private theorem check7_2 : sample.check ((6,17),1240) entries=true := by
  apply check_from_cache sample ((6,17),1240) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 29 6 18
private theorem check7_3 : sample.check ((6,18),1327) entries=true := by
  apply check_from_cache sample ((6,18),1327) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 29 6 19
private theorem check7_4 : sample.check ((6,19),1390) entries=true := by
  apply check_from_cache sample ((6,19),1390) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 29 6 20
private theorem check7_5 : sample.check ((6,20),1450) entries=true := by
  apply check_from_cache sample ((6,20),1450) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 29 6 21
private theorem check7_6 : sample.check ((6,21),1484) entries=true := by
  apply check_from_cache sample ((6,21),1484) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 29 6 22
private theorem check7_7 : sample.check ((6,22),1512) entries=true := by
  apply check_from_cache sample ((6,22),1512) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 29 6 23
private theorem check7_8 : sample.check ((6,23),1512) entries=true := by
  apply check_from_cache sample ((6,23),1512) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 29 6 24
private theorem check7_9 : sample.check ((6,24),1503) entries=true := by
  apply check_from_cache sample ((6,24),1503) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 29 6 25
private theorem check7_10 : sample.check ((6,25),1464) entries=true := by
  apply check_from_cache sample ((6,25),1464) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 29 6 26
private theorem check7_11 : sample.check ((6,26),1413) entries=true := by
  apply check_from_cache sample ((6,26),1413) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,15),1044) entries && (sample.check ((6,16),1153) entries && (sample.check ((6,17),1240) entries && (sample.check ((6,18),1327) entries && (sample.check ((6,19),1390) entries && (sample.check ((6,20),1450) entries && (sample.check ((6,21),1484) entries && (sample.check ((6,22),1512) entries && (sample.check ((6,23),1512) entries && (sample.check ((6,24),1503) entries && (sample.check ((6,25),1464) entries && (sample.check ((6,26),1413) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N29
