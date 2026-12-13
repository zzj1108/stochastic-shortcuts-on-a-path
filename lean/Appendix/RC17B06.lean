import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private def cols6_0 : List Nat := columnHints% 17 6 16
private theorem check6_0 : sample.check ((6,16),205) entries=true := by
  apply check_from_cache sample ((6,16),205) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check6_1 : sample.check ((7,10),112) entries=true := by decide +kernel
private def cols6_2 : List Nat := columnHints% 17 7 11
private theorem check6_2 : sample.check ((7,11),158) entries=true := by
  apply check_from_cache sample ((7,11),158) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 17 7 12
private theorem check6_3 : sample.check ((7,12),186) entries=true := by
  apply check_from_cache sample ((7,12),186) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 17 7 13
private theorem check6_4 : sample.check ((7,13),209) entries=true := by
  apply check_from_cache sample ((7,13),209) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 17 7 14
private theorem check6_5 : sample.check ((7,14),212) entries=true := by
  apply check_from_cache sample ((7,14),212) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 17 7 15
private theorem check6_6 : sample.check ((7,15),207) entries=true := by
  apply check_from_cache sample ((7,15),207) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 17 7 16
private theorem check6_7 : sample.check ((7,16),180) entries=true := by
  apply check_from_cache sample ((7,16),180) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check6_8 : sample.check ((8,11),108) entries=true := by decide +kernel
private theorem check6_9 : sample.check ((8,12),149) entries=true := by decide +kernel
private theorem check6_10 : sample.check ((8,13),170) entries=true := by decide +kernel
private def cols6_11 : List Nat := columnHints% 17 8 14
private theorem check6_11 : sample.check ((8,14),184) entries=true := by
  apply check_from_cache sample ((8,14),184) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,16),205) entries && (sample.check ((7,10),112) entries && (sample.check ((7,11),158) entries && (sample.check ((7,12),186) entries && (sample.check ((7,13),209) entries && (sample.check ((7,14),212) entries && (sample.check ((7,15),207) entries && (sample.check ((7,16),180) entries && (sample.check ((8,11),108) entries && (sample.check ((8,12),149) entries && (sample.check ((8,13),170) entries && (sample.check ((8,14),184) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N17
