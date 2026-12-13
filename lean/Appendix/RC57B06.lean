import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols6_0 : List Nat := columnHints% 57 7 43
private theorem check6_0 : sample.check ((7,43),11774) entries=true := by
  apply check_from_cache sample ((7,43),11774) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 57 7 44
private theorem check6_1 : sample.check ((7,44),11802) entries=true := by
  apply check_from_cache sample ((7,44),11802) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 57 7 45
private theorem check6_2 : sample.check ((7,45),11817) entries=true := by
  apply check_from_cache sample ((7,45),11817) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 57 7 46
private theorem check6_3 : sample.check ((7,46),11780) entries=true := by
  apply check_from_cache sample ((7,46),11780) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 57 7 47
private theorem check6_4 : sample.check ((7,47),11727) entries=true := by
  apply check_from_cache sample ((7,47),11727) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 57 7 48
private theorem check6_5 : sample.check ((7,48),11620) entries=true := by
  apply check_from_cache sample ((7,48),11620) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 57 7 49
private theorem check6_6 : sample.check ((7,49),11494) entries=true := by
  apply check_from_cache sample ((7,49),11494) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 57 7 50
private theorem check6_7 : sample.check ((7,50),11312) entries=true := by
  apply check_from_cache sample ((7,50),11312) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 57 7 51
private theorem check6_8 : sample.check ((7,51),11108) entries=true := by
  apply check_from_cache sample ((7,51),11108) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 57 7 52
private theorem check6_9 : sample.check ((7,52),10846) entries=true := by
  apply check_from_cache sample ((7,52),10846) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 57 7 53
private theorem check6_10 : sample.check ((7,53),10559) entries=true := by
  apply check_from_cache sample ((7,53),10559) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 57 8 35
private theorem check6_11 : sample.check ((8,35),10556) entries=true := by
  apply check_from_cache sample ((8,35),10556) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,43),11774) entries && (sample.check ((7,44),11802) entries && (sample.check ((7,45),11817) entries && (sample.check ((7,46),11780) entries && (sample.check ((7,47),11727) entries && (sample.check ((7,48),11620) entries && (sample.check ((7,49),11494) entries && (sample.check ((7,50),11312) entries && (sample.check ((7,51),11108) entries && (sample.check ((7,52),10846) entries && (sample.check ((7,53),10559) entries && (sample.check ((8,35),10556) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N57
