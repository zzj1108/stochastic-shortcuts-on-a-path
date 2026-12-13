import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols6_0 : List Nat := columnHints% 51 6 48
private theorem check6_0 : sample.check ((6,48),7331) entries=true := by
  apply check_from_cache sample ((6,48),7331) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 51 7 31
private theorem check6_1 : sample.check ((7,31),7453) entries=true := by
  apply check_from_cache sample ((7,31),7453) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 51 7 32
private theorem check6_2 : sample.check ((7,32),7652) entries=true := by
  apply check_from_cache sample ((7,32),7652) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 51 7 33
private theorem check6_3 : sample.check ((7,33),7850) entries=true := by
  apply check_from_cache sample ((7,33),7850) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 51 7 34
private theorem check6_4 : sample.check ((7,34),8008) entries=true := by
  apply check_from_cache sample ((7,34),8008) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 51 7 35
private theorem check6_5 : sample.check ((7,35),8162) entries=true := by
  apply check_from_cache sample ((7,35),8162) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 51 7 36
private theorem check6_6 : sample.check ((7,36),8274) entries=true := by
  apply check_from_cache sample ((7,36),8274) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 51 7 37
private theorem check6_7 : sample.check ((7,37),8379) entries=true := by
  apply check_from_cache sample ((7,37),8379) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 51 7 38
private theorem check6_8 : sample.check ((7,38),8440) entries=true := by
  apply check_from_cache sample ((7,38),8440) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 51 7 39
private theorem check6_9 : sample.check ((7,39),8491) entries=true := by
  apply check_from_cache sample ((7,39),8491) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 51 7 40
private theorem check6_10 : sample.check ((7,40),8496) entries=true := by
  apply check_from_cache sample ((7,40),8496) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 51 7 41
private theorem check6_11 : sample.check ((7,41),8488) entries=true := by
  apply check_from_cache sample ((7,41),8488) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,48),7331) entries && (sample.check ((7,31),7453) entries && (sample.check ((7,32),7652) entries && (sample.check ((7,33),7850) entries && (sample.check ((7,34),8008) entries && (sample.check ((7,35),8162) entries && (sample.check ((7,36),8274) entries && (sample.check ((7,37),8379) entries && (sample.check ((7,38),8440) entries && (sample.check ((7,39),8491) entries && (sample.check ((7,40),8496) entries && (sample.check ((7,41),8488) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N51
