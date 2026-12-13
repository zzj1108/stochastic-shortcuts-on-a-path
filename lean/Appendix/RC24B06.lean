import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols6_0 : List Nat := columnHints% 24 5 11
private theorem check6_0 : sample.check ((5,11),467) entries=true := by
  apply check_from_cache sample ((5,11),467) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 24 5 12
private theorem check6_1 : sample.check ((5,12),542) entries=true := by
  apply check_from_cache sample ((5,12),542) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 24 5 13
private theorem check6_2 : sample.check ((5,13),620) entries=true := by
  apply check_from_cache sample ((5,13),620) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 24 5 14
private theorem check6_3 : sample.check ((5,14),680) entries=true := by
  apply check_from_cache sample ((5,14),680) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 24 5 15
private theorem check6_4 : sample.check ((5,15),740) entries=true := by
  apply check_from_cache sample ((5,15),740) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 24 5 16
private theorem check6_5 : sample.check ((5,16),780) entries=true := by
  apply check_from_cache sample ((5,16),780) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 24 5 17
private theorem check6_6 : sample.check ((5,17),817) entries=true := by
  apply check_from_cache sample ((5,17),817) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 24 5 18
private theorem check6_7 : sample.check ((5,18),832) entries=true := by
  apply check_from_cache sample ((5,18),832) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 24 5 19
private theorem check6_8 : sample.check ((5,19),841) entries=true := by
  apply check_from_cache sample ((5,19),841) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 24 5 20
private theorem check6_9 : sample.check ((5,20),826) entries=true := by
  apply check_from_cache sample ((5,20),826) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 24 5 21
private theorem check6_10 : sample.check ((5,21),802) entries=true := by
  apply check_from_cache sample ((5,21),802) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 24 5 22
private theorem check6_11 : sample.check ((5,22),752) entries=true := by
  apply check_from_cache sample ((5,22),752) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,11),467) entries && (sample.check ((5,12),542) entries && (sample.check ((5,13),620) entries && (sample.check ((5,14),680) entries && (sample.check ((5,15),740) entries && (sample.check ((5,16),780) entries && (sample.check ((5,17),817) entries && (sample.check ((5,18),832) entries && (sample.check ((5,19),841) entries && (sample.check ((5,20),826) entries && (sample.check ((5,21),802) entries && (sample.check ((5,22),752) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N24
