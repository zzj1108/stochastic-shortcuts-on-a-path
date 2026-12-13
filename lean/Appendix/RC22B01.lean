import Appendix.RC22Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
private def cols1_0 : List Nat := columnHints% 22 1 19
private theorem check1_0 : sample.check ((1,19),562) entries=true := by
  apply check_from_cache sample ((1,19),562) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 22 1 20
private theorem check1_1 : sample.check ((1,20),528) entries=true := by
  apply check_from_cache sample ((1,20),528) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 22 1 21
private theorem check1_2 : sample.check ((1,21),485) entries=true := by
  apply check_from_cache sample ((1,21),485) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 22 2 12
private theorem check1_3 : sample.check ((2,12),492) entries=true := by
  apply check_from_cache sample ((2,12),492) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 22 2 13
private theorem check1_4 : sample.check ((2,13),530) entries=true := by
  apply check_from_cache sample ((2,13),530) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 22 2 14
private theorem check1_5 : sample.check ((2,14),569) entries=true := by
  apply check_from_cache sample ((2,14),569) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 22 2 15
private theorem check1_6 : sample.check ((2,15),592) entries=true := by
  apply check_from_cache sample ((2,15),592) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 22 2 16
private theorem check1_7 : sample.check ((2,16),613) entries=true := by
  apply check_from_cache sample ((2,16),613) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 22 2 17
private theorem check1_8 : sample.check ((2,17),616) entries=true := by
  apply check_from_cache sample ((2,17),616) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 22 2 18
private theorem check1_9 : sample.check ((2,18),614) entries=true := by
  apply check_from_cache sample ((2,18),614) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 22 2 19
private theorem check1_10 : sample.check ((2,19),592) entries=true := by
  apply check_from_cache sample ((2,19),592) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 22 2 20
private theorem check1_11 : sample.check ((2,20),562) entries=true := by
  apply check_from_cache sample ((2,20),562) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,19),562) entries && (sample.check ((1,20),528) entries && (sample.check ((1,21),485) entries && (sample.check ((2,12),492) entries && (sample.check ((2,13),530) entries && (sample.check ((2,14),569) entries && (sample.check ((2,15),592) entries && (sample.check ((2,16),613) entries && (sample.check ((2,17),616) entries && (sample.check ((2,18),614) entries && (sample.check ((2,19),592) entries && (sample.check ((2,20),562) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N22
