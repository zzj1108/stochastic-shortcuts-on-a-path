import Appendix.RC14Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N14
open Cert
private def cols5_0 : List Nat := columnHints% 14 6 11
private theorem check5_0 : sample.check ((6,11),104) entries=true := by
  apply check_from_cache sample ((6,11),104) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 14 6 12
private theorem check5_1 : sample.check ((6,12),107) entries=true := by
  apply check_from_cache sample ((6,12),107) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 14 6 13
private theorem check5_2 : sample.check ((6,13),92) entries=true := by
  apply check_from_cache sample ((6,13),92) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 14 7 9
private theorem check5_3 : sample.check ((7,9),40) entries=true := by
  apply check_from_cache sample ((7,9),40) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 14 7 10
private theorem check5_4 : sample.check ((7,10),64) entries=true := by
  apply check_from_cache sample ((7,10),64) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 14 7 11
private theorem check5_5 : sample.check ((7,11),83) entries=true := by
  apply check_from_cache sample ((7,11),83) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 14 7 12
private theorem check5_6 : sample.check ((7,12),84) entries=true := by
  apply check_from_cache sample ((7,12),84) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 14 7 13
private theorem check5_7 : sample.check ((7,13),77) entries=true := by
  apply check_from_cache sample ((7,13),77) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 14 8 10
private theorem check5_8 : sample.check ((8,10),36) entries=true := by
  apply check_from_cache sample ((8,10),36) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 14 8 11
private theorem check5_9 : sample.check ((8,11),54) entries=true := by
  apply check_from_cache sample ((8,11),54) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 14 8 12
private theorem check5_10 : sample.check ((8,12),65) entries=true := by
  apply check_from_cache sample ((8,12),65) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 14 8 13
private theorem check5_11 : sample.check ((8,13),56) entries=true := by
  apply check_from_cache sample ((8,13),56) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,11),104) entries && (sample.check ((6,12),107) entries && (sample.check ((6,13),92) entries && (sample.check ((7,9),40) entries && (sample.check ((7,10),64) entries && (sample.check ((7,11),83) entries && (sample.check ((7,12),84) entries && (sample.check ((7,13),77) entries && (sample.check ((8,10),36) entries && (sample.check ((8,11),54) entries && (sample.check ((8,12),65) entries && (sample.check ((8,13),56) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N14
