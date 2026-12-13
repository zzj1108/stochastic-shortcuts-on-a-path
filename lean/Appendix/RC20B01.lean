import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols1_0 : List Nat := columnHints% 20 0 15
private theorem check1_0 : sample.check ((0,15),392) entries=true := by
  apply check_from_cache sample ((0,15),392) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 20 0 16
private theorem check1_1 : sample.check ((0,16),396) entries=true := by
  apply check_from_cache sample ((0,16),396) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 20 0 17
private theorem check1_2 : sample.check ((0,17),384) entries=true := by
  apply check_from_cache sample ((0,17),384) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 20 0 18
private theorem check1_3 : sample.check ((0,18),366) entries=true := by
  apply check_from_cache sample ((0,18),366) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 20 0 19
private theorem check1_4 : sample.check ((0,19),330) entries=true := by
  apply check_from_cache sample ((0,19),330) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 20 1 3
private theorem check1_5 : sample.check ((1,3),34) entries=true := by
  apply check_from_cache sample ((1,3),34) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 20 1 4
private theorem check1_6 : sample.check ((1,4),64) entries=true := by
  apply check_from_cache sample ((1,4),64) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 20 1 5
private theorem check1_7 : sample.check ((1,5),107) entries=true := by
  apply check_from_cache sample ((1,5),107) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 20 1 6
private theorem check1_8 : sample.check ((1,6),144) entries=true := by
  apply check_from_cache sample ((1,6),144) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 20 1 7
private theorem check1_9 : sample.check ((1,7),191) entries=true := by
  apply check_from_cache sample ((1,7),191) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 20 1 8
private theorem check1_10 : sample.check ((1,8),230) entries=true := by
  apply check_from_cache sample ((1,8),230) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 20 1 9
private theorem check1_11 : sample.check ((1,9),276) entries=true := by
  apply check_from_cache sample ((1,9),276) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,15),392) entries && (sample.check ((0,16),396) entries && (sample.check ((0,17),384) entries && (sample.check ((0,18),366) entries && (sample.check ((0,19),330) entries && (sample.check ((1,3),34) entries && (sample.check ((1,4),64) entries && (sample.check ((1,5),107) entries && (sample.check ((1,6),144) entries && (sample.check ((1,7),191) entries && (sample.check ((1,8),230) entries && (sample.check ((1,9),276) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N20
