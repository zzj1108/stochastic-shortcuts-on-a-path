import Appendix.RC09Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N9
open Cert
private def cols1_0 : List Nat := columnHints% 9 1 8
private theorem check1_0 : sample.check ((1,8),32) entries=true := by
  apply check_from_cache sample ((1,8),32) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 9 2 4
private theorem check1_1 : sample.check ((2,4),15) entries=true := by
  apply check_from_cache sample ((2,4),15) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 9 2 5
private theorem check1_2 : sample.check ((2,5),24) entries=true := by
  apply check_from_cache sample ((2,5),24) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 9 2 6
private theorem check1_3 : sample.check ((2,6),33) entries=true := by
  apply check_from_cache sample ((2,6),33) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 9 2 7
private theorem check1_4 : sample.check ((2,7),34) entries=true := by
  apply check_from_cache sample ((2,7),34) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 9 2 8
private theorem check1_5 : sample.check ((2,8),32) entries=true := by
  apply check_from_cache sample ((2,8),32) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 9 3 5
private theorem check1_6 : sample.check ((3,5),16) entries=true := by
  apply check_from_cache sample ((3,5),16) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 9 3 6
private theorem check1_7 : sample.check ((3,6),24) entries=true := by
  apply check_from_cache sample ((3,6),24) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 9 3 7
private theorem check1_8 : sample.check ((3,7),30) entries=true := by
  apply check_from_cache sample ((3,7),30) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 9 3 8
private theorem check1_9 : sample.check ((3,8),26) entries=true := by
  apply check_from_cache sample ((3,8),26) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 9 4 6
private theorem check1_10 : sample.check ((4,6),15) entries=true := by
  apply check_from_cache sample ((4,6),15) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 9 4 7
private theorem check1_11 : sample.check ((4,7),20) entries=true := by
  apply check_from_cache sample ((4,7),20) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,8),32) entries && (sample.check ((2,4),15) entries && (sample.check ((2,5),24) entries && (sample.check ((2,6),33) entries && (sample.check ((2,7),34) entries && (sample.check ((2,8),32) entries && (sample.check ((3,5),16) entries && (sample.check ((3,6),24) entries && (sample.check ((3,7),30) entries && (sample.check ((3,8),26) entries && (sample.check ((4,6),15) entries && (sample.check ((4,7),20) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N9
