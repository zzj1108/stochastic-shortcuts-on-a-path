import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols6_0 : List Nat := columnHints% 56 11 47
private theorem check6_0 : sample.check ((11,47),11345) entries=true := by
  apply check_from_cache sample ((11,47),11345) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 56 11 48
private theorem check6_1 : sample.check ((11,48),11208) entries=true := by
  apply check_from_cache sample ((11,48),11208) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 56 11 49
private theorem check6_2 : sample.check ((11,49),11049) entries=true := by
  apply check_from_cache sample ((11,49),11049) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check6_3 : sample.check ((11,50),10830) entries=true := by decide +kernel
private theorem check6_4 : sample.check ((12,38),10820) entries=true := by decide +kernel
private def cols6_5 : List Nat := columnHints% 56 12 39
private theorem check6_5 : sample.check ((12,39),10998) entries=true := by
  apply check_from_cache sample ((12,39),10998) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 56 12 40
private theorem check6_6 : sample.check ((12,40),11167) entries=true := by
  apply check_from_cache sample ((12,40),11167) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 56 12 41
private theorem check6_7 : sample.check ((12,41),11284) entries=true := by
  apply check_from_cache sample ((12,41),11284) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 56 12 42
private theorem check6_8 : sample.check ((12,42),11389) entries=true := by
  apply check_from_cache sample ((12,42),11389) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 56 12 43
private theorem check6_9 : sample.check ((12,43),11440) entries=true := by
  apply check_from_cache sample ((12,43),11440) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 56 12 44
private theorem check6_10 : sample.check ((12,44),11476) entries=true := by
  apply check_from_cache sample ((12,44),11476) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 56 12 45
private theorem check6_11 : sample.check ((12,45),11456) entries=true := by
  apply check_from_cache sample ((12,45),11456) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,47),11345) entries && (sample.check ((11,48),11208) entries && (sample.check ((11,49),11049) entries && (sample.check ((11,50),10830) entries && (sample.check ((12,38),10820) entries && (sample.check ((12,39),10998) entries && (sample.check ((12,40),11167) entries && (sample.check ((12,41),11284) entries && (sample.check ((12,42),11389) entries && (sample.check ((12,43),11440) entries && (sample.check ((12,44),11476) entries && (sample.check ((12,45),11456) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N56
