import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private def cols6_0 : List Nat := columnHints% 52 11 45
private theorem check6_0 : sample.check ((11,45),8876) entries=true := by
  apply check_from_cache sample ((11,45),8876) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check6_1 : sample.check ((11,46),8704) entries=true := by decide +kernel
private def cols6_2 : List Nat := columnHints% 52 12 36
private theorem check6_2 : sample.check ((12,36),8678) entries=true := by
  apply check_from_cache sample ((12,36),8678) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 52 12 37
private theorem check6_3 : sample.check ((12,37),8816) entries=true := by
  apply check_from_cache sample ((12,37),8816) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 52 12 38
private theorem check6_4 : sample.check ((12,38),8944) entries=true := by
  apply check_from_cache sample ((12,38),8944) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 52 12 39
private theorem check6_5 : sample.check ((12,39),9022) entries=true := by
  apply check_from_cache sample ((12,39),9022) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 52 12 40
private theorem check6_6 : sample.check ((12,40),9087) entries=true := by
  apply check_from_cache sample ((12,40),9087) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 52 12 41
private theorem check6_7 : sample.check ((12,41),9100) entries=true := by
  apply check_from_cache sample ((12,41),9100) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 52 12 42
private theorem check6_8 : sample.check ((12,42),9097) entries=true := by
  apply check_from_cache sample ((12,42),9097) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 52 12 43
private theorem check6_9 : sample.check ((12,43),9040) entries=true := by
  apply check_from_cache sample ((12,43),9040) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 52 12 44
private theorem check6_10 : sample.check ((12,44),8964) entries=true := by
  apply check_from_cache sample ((12,44),8964) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 52 12 45
private theorem check6_11 : sample.check ((12,45),8832) entries=true := by
  apply check_from_cache sample ((12,45),8832) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,45),8876) entries && (sample.check ((11,46),8704) entries && (sample.check ((12,36),8678) entries && (sample.check ((12,37),8816) entries && (sample.check ((12,38),8944) entries && (sample.check ((12,39),9022) entries && (sample.check ((12,40),9087) entries && (sample.check ((12,41),9100) entries && (sample.check ((12,42),9097) entries && (sample.check ((12,43),9040) entries && (sample.check ((12,44),8964) entries && (sample.check ((12,45),8832) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N52
