import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols1_0 : List Nat := columnHints% 26 0 25
private theorem check1_0 : sample.check ((0,25),728) entries=true := by
  apply check_from_cache sample ((0,25),728) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 26 1 12
private theorem check1_1 : sample.check ((1,12),620) entries=true := by
  apply check_from_cache sample ((1,12),620) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 26 1 13
private theorem check1_2 : sample.check ((1,13),691) entries=true := by
  apply check_from_cache sample ((1,13),691) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 26 1 14
private theorem check1_3 : sample.check ((1,14),748) entries=true := by
  apply check_from_cache sample ((1,14),748) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 26 1 15
private theorem check1_4 : sample.check ((1,15),809) entries=true := by
  apply check_from_cache sample ((1,15),809) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 26 1 16
private theorem check1_5 : sample.check ((1,16),854) entries=true := by
  apply check_from_cache sample ((1,16),854) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 26 1 17
private theorem check1_6 : sample.check ((1,17),900) entries=true := by
  apply check_from_cache sample ((1,17),900) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 26 1 18
private theorem check1_7 : sample.check ((1,18),928) entries=true := by
  apply check_from_cache sample ((1,18),928) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 26 1 19
private theorem check1_8 : sample.check ((1,19),954) entries=true := by
  apply check_from_cache sample ((1,19),954) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 26 1 20
private theorem check1_9 : sample.check ((1,20),960) entries=true := by
  apply check_from_cache sample ((1,20),960) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 26 1 21
private theorem check1_10 : sample.check ((1,21),961) entries=true := by
  apply check_from_cache sample ((1,21),961) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 26 1 22
private theorem check1_11 : sample.check ((1,22),940) entries=true := by
  apply check_from_cache sample ((1,22),940) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,25),728) entries && (sample.check ((1,12),620) entries && (sample.check ((1,13),691) entries && (sample.check ((1,14),748) entries && (sample.check ((1,15),809) entries && (sample.check ((1,16),854) entries && (sample.check ((1,17),900) entries && (sample.check ((1,18),928) entries && (sample.check ((1,19),954) entries && (sample.check ((1,20),960) entries && (sample.check ((1,21),961) entries && (sample.check ((1,22),940) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N26
