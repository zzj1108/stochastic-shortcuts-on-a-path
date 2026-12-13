import Appendix.RC08Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N8
open Cert
private def cols0_0 : List Nat := columnHints% 8 0 2
private theorem check0_0 : sample.check ((0,2),6) entries=true := by
  apply check_from_cache sample ((0,2),6) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 8 0 3
private theorem check0_1 : sample.check ((0,3),10) entries=true := by
  apply check_from_cache sample ((0,3),10) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 8 0 4
private theorem check0_2 : sample.check ((0,4),17) entries=true := by
  apply check_from_cache sample ((0,4),17) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 8 0 5
private theorem check0_3 : sample.check ((0,5),20) entries=true := by
  apply check_from_cache sample ((0,5),20) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 8 0 6
private theorem check0_4 : sample.check ((0,6),23) entries=true := by
  apply check_from_cache sample ((0,6),23) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 8 0 7
private theorem check0_5 : sample.check ((0,7),20) entries=true := by
  apply check_from_cache sample ((0,7),20) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 8 1 3
private theorem check0_6 : sample.check ((1,3),10) entries=true := by
  apply check_from_cache sample ((1,3),10) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 8 1 4
private theorem check0_7 : sample.check ((1,4),16) entries=true := by
  apply check_from_cache sample ((1,4),16) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 8 1 5
private theorem check0_8 : sample.check ((1,5),23) entries=true := by
  apply check_from_cache sample ((1,5),23) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 8 1 6
private theorem check0_9 : sample.check ((1,6),24) entries=true := by
  apply check_from_cache sample ((1,6),24) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 8 1 7
private theorem check0_10 : sample.check ((1,7),23) entries=true := by
  apply check_from_cache sample ((1,7),23) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 8 2 4
private theorem check0_11 : sample.check ((2,4),12) entries=true := by
  apply check_from_cache sample ((2,4),12) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,2),6) entries && (sample.check ((0,3),10) entries && (sample.check ((0,4),17) entries && (sample.check ((0,5),20) entries && (sample.check ((0,6),23) entries && (sample.check ((0,7),20) entries && (sample.check ((1,3),10) entries && (sample.check ((1,4),16) entries && (sample.check ((1,5),23) entries && (sample.check ((1,6),24) entries && (sample.check ((1,7),23) entries && (sample.check ((2,4),12) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N8
