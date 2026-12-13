import Appendix.RC16Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private def cols5_0 : List Nat := columnHints% 16 5 7
private theorem check5_0 : sample.check ((5,7),54) entries=true := by
  apply check_from_cache sample ((5,7),54) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 16 5 8
private theorem check5_1 : sample.check ((5,8),96) entries=true := by
  apply check_from_cache sample ((5,8),96) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 16 5 9
private theorem check5_2 : sample.check ((5,9),139) entries=true := by
  apply check_from_cache sample ((5,9),139) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 16 5 10
private theorem check5_3 : sample.check ((5,10),168) entries=true := by
  apply check_from_cache sample ((5,10),168) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 16 5 11
private theorem check5_4 : sample.check ((5,11),195) entries=true := by
  apply check_from_cache sample ((5,11),195) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 16 5 12
private theorem check5_5 : sample.check ((5,12),206) entries=true := by
  apply check_from_cache sample ((5,12),206) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 16 5 13
private theorem check5_6 : sample.check ((5,13),212) entries=true := by
  apply check_from_cache sample ((5,13),212) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 16 5 14
private theorem check5_7 : sample.check ((5,14),200) entries=true := by
  apply check_from_cache sample ((5,14),200) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 16 5 15
private theorem check5_8 : sample.check ((5,15),180) entries=true := by
  apply check_from_cache sample ((5,15),180) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 16 6 8
private theorem check5_9 : sample.check ((6,8),56) entries=true := by
  apply check_from_cache sample ((6,8),56) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 16 6 9
private theorem check5_10 : sample.check ((6,9),98) entries=true := by
  apply check_from_cache sample ((6,9),98) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 16 6 10
private theorem check5_11 : sample.check ((6,10),139) entries=true := by
  apply check_from_cache sample ((6,10),139) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,7),54) entries && (sample.check ((5,8),96) entries && (sample.check ((5,9),139) entries && (sample.check ((5,10),168) entries && (sample.check ((5,11),195) entries && (sample.check ((5,12),206) entries && (sample.check ((5,13),212) entries && (sample.check ((5,14),200) entries && (sample.check ((5,15),180) entries && (sample.check ((6,8),56) entries && (sample.check ((6,9),98) entries && (sample.check ((6,10),139) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N16
