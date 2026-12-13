import Appendix.RC19Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
private def cols1_0 : List Nat := columnHints% 19 1 6
private theorem check1_0 : sample.check ((1,6),134) entries=true := by
  apply check_from_cache sample ((1,6),134) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 19 1 7
private theorem check1_1 : sample.check ((1,7),177) entries=true := by
  apply check_from_cache sample ((1,7),177) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 19 1 8
private theorem check1_2 : sample.check ((1,8),212) entries=true := by
  apply check_from_cache sample ((1,8),212) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 19 1 9
private theorem check1_3 : sample.check ((1,9),253) entries=true := by
  apply check_from_cache sample ((1,9),253) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 19 1 10
private theorem check1_4 : sample.check ((1,10),284) entries=true := by
  apply check_from_cache sample ((1,10),284) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 19 1 11
private theorem check1_5 : sample.check ((1,11),318) entries=true := by
  apply check_from_cache sample ((1,11),318) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 19 1 12
private theorem check1_6 : sample.check ((1,12),340) entries=true := by
  apply check_from_cache sample ((1,12),340) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 19 1 13
private theorem check1_7 : sample.check ((1,13),362) entries=true := by
  apply check_from_cache sample ((1,13),362) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 19 1 14
private theorem check1_8 : sample.check ((1,14),370) entries=true := by
  apply check_from_cache sample ((1,14),370) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 19 1 15
private theorem check1_9 : sample.check ((1,15),375) entries=true := by
  apply check_from_cache sample ((1,15),375) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 19 1 16
private theorem check1_10 : sample.check ((1,16),364) entries=true := by
  apply check_from_cache sample ((1,16),364) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 19 1 17
private theorem check1_11 : sample.check ((1,17),347) entries=true := by
  apply check_from_cache sample ((1,17),347) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,6),134) entries && (sample.check ((1,7),177) entries && (sample.check ((1,8),212) entries && (sample.check ((1,9),253) entries && (sample.check ((1,10),284) entries && (sample.check ((1,11),318) entries && (sample.check ((1,12),340) entries && (sample.check ((1,13),362) entries && (sample.check ((1,14),370) entries && (sample.check ((1,15),375) entries && (sample.check ((1,16),364) entries && (sample.check ((1,17),347) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N19
