import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private def cols0_0 : List Nat := columnHints% 15 0 2
private theorem check0_0 : sample.check ((0,2),13) entries=true := by
  apply check_from_cache sample ((0,2),13) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 15 0 3
private theorem check0_1 : sample.check ((0,3),24) entries=true := by
  apply check_from_cache sample ((0,3),24) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 15 0 4
private theorem check0_2 : sample.check ((0,4),45) entries=true := by
  apply check_from_cache sample ((0,4),45) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 15 0 5
private theorem check0_3 : sample.check ((0,5),62) entries=true := by
  apply check_from_cache sample ((0,5),62) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 15 0 6
private theorem check0_4 : sample.check ((0,6),86) entries=true := by
  apply check_from_cache sample ((0,6),86) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 15 0 7
private theorem check0_5 : sample.check ((0,7),104) entries=true := by
  apply check_from_cache sample ((0,7),104) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 15 0 8
private theorem check0_6 : sample.check ((0,8),126) entries=true := by
  apply check_from_cache sample ((0,8),126) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 15 0 9
private theorem check0_7 : sample.check ((0,9),140) entries=true := by
  apply check_from_cache sample ((0,9),140) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 15 0 10
private theorem check0_8 : sample.check ((0,10),155) entries=true := by
  apply check_from_cache sample ((0,10),155) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 15 0 11
private theorem check0_9 : sample.check ((0,11),160) entries=true := by
  apply check_from_cache sample ((0,11),160) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 15 0 12
private theorem check0_10 : sample.check ((0,12),163) entries=true := by
  apply check_from_cache sample ((0,12),163) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 15 0 13
private theorem check0_11 : sample.check ((0,13),154) entries=true := by
  apply check_from_cache sample ((0,13),154) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,2),13) entries && (sample.check ((0,3),24) entries && (sample.check ((0,4),45) entries && (sample.check ((0,5),62) entries && (sample.check ((0,6),86) entries && (sample.check ((0,7),104) entries && (sample.check ((0,8),126) entries && (sample.check ((0,9),140) entries && (sample.check ((0,10),155) entries && (sample.check ((0,11),160) entries && (sample.check ((0,12),163) entries && (sample.check ((0,13),154) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N15
