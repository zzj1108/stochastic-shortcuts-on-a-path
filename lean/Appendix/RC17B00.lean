import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private def cols0_0 : List Nat := columnHints% 17 0 5
private theorem check0_0 : sample.check ((0,5),74) entries=true := by
  apply check_from_cache sample ((0,5),74) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 17 0 6
private theorem check0_1 : sample.check ((0,6),104) entries=true := by
  apply check_from_cache sample ((0,6),104) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 17 0 7
private theorem check0_2 : sample.check ((0,7),128) entries=true := by
  apply check_from_cache sample ((0,7),128) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 17 0 8
private theorem check0_3 : sample.check ((0,8),158) entries=true := by
  apply check_from_cache sample ((0,8),158) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 17 0 9
private theorem check0_4 : sample.check ((0,9),180) entries=true := by
  apply check_from_cache sample ((0,9),180) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 17 0 10
private theorem check0_5 : sample.check ((0,10),205) entries=true := by
  apply check_from_cache sample ((0,10),205) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 17 0 11
private theorem check0_6 : sample.check ((0,11),220) entries=true := by
  apply check_from_cache sample ((0,11),220) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 17 0 12
private theorem check0_7 : sample.check ((0,12),235) entries=true := by
  apply check_from_cache sample ((0,12),235) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 17 0 13
private theorem check0_8 : sample.check ((0,13),238) entries=true := by
  apply check_from_cache sample ((0,13),238) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 17 0 14
private theorem check0_9 : sample.check ((0,14),238) entries=true := by
  apply check_from_cache sample ((0,14),238) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 17 0 15
private theorem check0_10 : sample.check ((0,15),224) entries=true := by
  apply check_from_cache sample ((0,15),224) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 17 0 16
private theorem check0_11 : sample.check ((0,16),204) entries=true := by
  apply check_from_cache sample ((0,16),204) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,5),74) entries && (sample.check ((0,6),104) entries && (sample.check ((0,7),128) entries && (sample.check ((0,8),158) entries && (sample.check ((0,9),180) entries && (sample.check ((0,10),205) entries && (sample.check ((0,11),220) entries && (sample.check ((0,12),235) entries && (sample.check ((0,13),238) entries && (sample.check ((0,14),238) entries && (sample.check ((0,15),224) entries && (sample.check ((0,16),204) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N17
