import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private def cols2_0 : List Nat := columnHints% 15 1 14
private theorem check2_0 : sample.check ((1,14),154) entries=true := by
  apply check_from_cache sample ((1,14),154) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 15 2 4
private theorem check2_1 : sample.check ((2,4),33) entries=true := by
  apply check_from_cache sample ((2,4),33) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 15 2 5
private theorem check2_2 : sample.check ((2,5),60) entries=true := by
  apply check_from_cache sample ((2,5),60) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 15 2 6
private theorem check2_3 : sample.check ((2,6),93) entries=true := by
  apply check_from_cache sample ((2,6),93) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 15 2 7
private theorem check2_4 : sample.check ((2,7),118) entries=true := by
  apply check_from_cache sample ((2,7),118) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 15 2 8
private theorem check2_5 : sample.check ((2,8),146) entries=true := by
  apply check_from_cache sample ((2,8),146) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 15 2 9
private theorem check2_6 : sample.check ((2,9),164) entries=true := by
  apply check_from_cache sample ((2,9),164) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 15 2 10
private theorem check2_7 : sample.check ((2,10),182) entries=true := by
  apply check_from_cache sample ((2,10),182) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 15 2 11
private theorem check2_8 : sample.check ((2,11),188) entries=true := by
  apply check_from_cache sample ((2,11),188) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 15 2 12
private theorem check2_9 : sample.check ((2,12),191) entries=true := by
  apply check_from_cache sample ((2,12),191) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 15 2 13
private theorem check2_10 : sample.check ((2,13),180) entries=true := by
  apply check_from_cache sample ((2,13),180) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 15 2 14
private theorem check2_11 : sample.check ((2,14),163) entries=true := by
  apply check_from_cache sample ((2,14),163) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,14),154) entries && (sample.check ((2,4),33) entries && (sample.check ((2,5),60) entries && (sample.check ((2,6),93) entries && (sample.check ((2,7),118) entries && (sample.check ((2,8),146) entries && (sample.check ((2,9),164) entries && (sample.check ((2,10),182) entries && (sample.check ((2,11),188) entries && (sample.check ((2,12),191) entries && (sample.check ((2,13),180) entries && (sample.check ((2,14),163) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N15
