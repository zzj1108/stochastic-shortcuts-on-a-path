import Appendix.RC16Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private def cols6_0 : List Nat := columnHints% 16 6 11
private theorem check6_0 : sample.check ((6,11),164) entries=true := by
  apply check_from_cache sample ((6,11),164) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 16 6 12
private theorem check6_1 : sample.check ((6,12),185) entries=true := by
  apply check_from_cache sample ((6,12),185) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 16 6 13
private theorem check6_2 : sample.check ((6,13),188) entries=true := by
  apply check_from_cache sample ((6,13),188) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 16 6 14
private theorem check6_3 : sample.check ((6,14),184) entries=true := by
  apply check_from_cache sample ((6,14),184) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 16 6 15
private theorem check6_4 : sample.check ((6,15),160) entries=true := by
  apply check_from_cache sample ((6,15),160) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 16 7 9
private theorem check6_5 : sample.check ((7,9),56) entries=true := by
  apply check_from_cache sample ((7,9),56) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 16 7 10
private theorem check6_6 : sample.check ((7,10),96) entries=true := by
  apply check_from_cache sample ((7,10),96) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 16 7 11
private theorem check6_7 : sample.check ((7,11),133) entries=true := by
  apply check_from_cache sample ((7,11),133) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 16 7 12
private theorem check6_8 : sample.check ((7,12),152) entries=true := by
  apply check_from_cache sample ((7,12),152) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 16 7 13
private theorem check6_9 : sample.check ((7,13),165) entries=true := by
  apply check_from_cache sample ((7,13),165) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 16 7 14
private theorem check6_10 : sample.check ((7,14),158) entries=true := by
  apply check_from_cache sample ((7,14),158) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 16 7 15
private theorem check6_11 : sample.check ((7,15),142) entries=true := by
  apply check_from_cache sample ((7,15),142) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,11),164) entries && (sample.check ((6,12),185) entries && (sample.check ((6,13),188) entries && (sample.check ((6,14),184) entries && (sample.check ((6,15),160) entries && (sample.check ((7,9),56) entries && (sample.check ((7,10),96) entries && (sample.check ((7,11),133) entries && (sample.check ((7,12),152) entries && (sample.check ((7,13),165) entries && (sample.check ((7,14),158) entries && (sample.check ((7,15),142) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N16
