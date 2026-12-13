import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols1_0 : List Nat := columnHints% 24 0 22
private theorem check1_0 : sample.check ((0,22),627) entries=true := by
  apply check_from_cache sample ((0,22),627) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 24 0 23
private theorem check1_1 : sample.check ((0,23),572) entries=true := by
  apply check_from_cache sample ((0,23),572) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 24 1 10
private theorem check1_2 : sample.check ((1,10),424) entries=true := by
  apply check_from_cache sample ((1,10),424) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 24 1 11
private theorem check1_3 : sample.check ((1,11),488) entries=true := by
  apply check_from_cache sample ((1,11),488) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 24 1 12
private theorem check1_4 : sample.check ((1,12),540) entries=true := by
  apply check_from_cache sample ((1,12),540) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 24 1 13
private theorem check1_5 : sample.check ((1,13),597) entries=true := by
  apply check_from_cache sample ((1,13),597) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 24 1 14
private theorem check1_6 : sample.check ((1,14),640) entries=true := by
  apply check_from_cache sample ((1,14),640) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 24 1 15
private theorem check1_7 : sample.check ((1,15),685) entries=true := by
  apply check_from_cache sample ((1,15),685) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 24 1 16
private theorem check1_8 : sample.check ((1,16),714) entries=true := by
  apply check_from_cache sample ((1,16),714) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 24 1 17
private theorem check1_9 : sample.check ((1,17),742) entries=true := by
  apply check_from_cache sample ((1,17),742) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 24 1 18
private theorem check1_10 : sample.check ((1,18),752) entries=true := by
  apply check_from_cache sample ((1,18),752) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 24 1 19
private theorem check1_11 : sample.check ((1,19),758) entries=true := by
  apply check_from_cache sample ((1,19),758) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,22),627) entries && (sample.check ((0,23),572) entries && (sample.check ((1,10),424) entries && (sample.check ((1,11),488) entries && (sample.check ((1,12),540) entries && (sample.check ((1,13),597) entries && (sample.check ((1,14),640) entries && (sample.check ((1,15),685) entries && (sample.check ((1,16),714) entries && (sample.check ((1,17),742) entries && (sample.check ((1,18),752) entries && (sample.check ((1,19),758) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N24
