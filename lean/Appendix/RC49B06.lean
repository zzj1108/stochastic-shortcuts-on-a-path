import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols6_0 : List Nat := columnHints% 49 6 39
private theorem check6_0 : sample.check ((6,39),7440) entries=true := by
  apply check_from_cache sample ((6,39),7440) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 49 6 40
private theorem check6_1 : sample.check ((6,40),7415) entries=true := by
  apply check_from_cache sample ((6,40),7415) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 49 6 41
private theorem check6_2 : sample.check ((6,41),7344) entries=true := by
  apply check_from_cache sample ((6,41),7344) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 49 6 42
private theorem check6_3 : sample.check ((6,42),7257) entries=true := by
  apply check_from_cache sample ((6,42),7257) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 49 6 43
private theorem check6_4 : sample.check ((6,43),7122) entries=true := by
  apply check_from_cache sample ((6,43),7122) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 49 6 44
private theorem check6_5 : sample.check ((6,44),6968) entries=true := by
  apply check_from_cache sample ((6,44),6968) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 49 6 45
private theorem check6_6 : sample.check ((6,45),6764) entries=true := by
  apply check_from_cache sample ((6,45),6764) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 49 6 46
private theorem check6_7 : sample.check ((6,46),6538) entries=true := by
  apply check_from_cache sample ((6,46),6538) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 49 7 29
private theorem check6_8 : sample.check ((7,29),6445) entries=true := by
  apply check_from_cache sample ((7,29),6445) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 49 7 30
private theorem check6_9 : sample.check ((7,30),6644) entries=true := by
  apply check_from_cache sample ((7,30),6644) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 49 7 31
private theorem check6_10 : sample.check ((7,31),6843) entries=true := by
  apply check_from_cache sample ((7,31),6843) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 49 7 32
private theorem check6_11 : sample.check ((7,32),7004) entries=true := by
  apply check_from_cache sample ((7,32),7004) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,39),7440) entries && (sample.check ((6,40),7415) entries && (sample.check ((6,41),7344) entries && (sample.check ((6,42),7257) entries && (sample.check ((6,43),7122) entries && (sample.check ((6,44),6968) entries && (sample.check ((6,45),6764) entries && (sample.check ((6,46),6538) entries && (sample.check ((7,29),6445) entries && (sample.check ((7,30),6644) entries && (sample.check ((7,31),6843) entries && (sample.check ((7,32),7004) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N49
