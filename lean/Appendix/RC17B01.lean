import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private def cols1_0 : List Nat := columnHints% 17 1 5
private theorem check1_0 : sample.check ((1,5),86) entries=true := by
  apply check_from_cache sample ((1,5),86) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 17 1 6
private theorem check1_1 : sample.check ((1,6),114) entries=true := by
  apply check_from_cache sample ((1,6),114) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 17 1 7
private theorem check1_2 : sample.check ((1,7),149) entries=true := by
  apply check_from_cache sample ((1,7),149) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 17 1 8
private theorem check1_3 : sample.check ((1,8),176) entries=true := by
  apply check_from_cache sample ((1,8),176) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 17 1 9
private theorem check1_4 : sample.check ((1,9),207) entries=true := by
  apply check_from_cache sample ((1,9),207) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 17 1 10
private theorem check1_5 : sample.check ((1,10),228) entries=true := by
  apply check_from_cache sample ((1,10),228) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 17 1 11
private theorem check1_6 : sample.check ((1,11),250) entries=true := by
  apply check_from_cache sample ((1,11),250) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 17 1 12
private theorem check1_7 : sample.check ((1,12),260) entries=true := by
  apply check_from_cache sample ((1,12),260) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 17 1 13
private theorem check1_8 : sample.check ((1,13),268) entries=true := by
  apply check_from_cache sample ((1,13),268) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 17 1 14
private theorem check1_9 : sample.check ((1,14),262) entries=true := by
  apply check_from_cache sample ((1,14),262) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 17 1 15
private theorem check1_10 : sample.check ((1,15),251) entries=true := by
  apply check_from_cache sample ((1,15),251) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 17 1 16
private theorem check1_11 : sample.check ((1,16),224) entries=true := by
  apply check_from_cache sample ((1,16),224) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,5),86) entries && (sample.check ((1,6),114) entries && (sample.check ((1,7),149) entries && (sample.check ((1,8),176) entries && (sample.check ((1,9),207) entries && (sample.check ((1,10),228) entries && (sample.check ((1,11),250) entries && (sample.check ((1,12),260) entries && (sample.check ((1,13),268) entries && (sample.check ((1,14),262) entries && (sample.check ((1,15),251) entries && (sample.check ((1,16),224) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N17
