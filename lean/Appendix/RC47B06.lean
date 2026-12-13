import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols6_0 : List Nat := columnHints% 47 6 34
private theorem check6_0 : sample.check ((6,34),6487) entries=true := by
  apply check_from_cache sample ((6,34),6487) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 47 6 35
private theorem check6_1 : sample.check ((6,35),6538) entries=true := by
  apply check_from_cache sample ((6,35),6538) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 47 6 36
private theorem check6_2 : sample.check ((6,36),6580) entries=true := by
  apply check_from_cache sample ((6,36),6580) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 47 6 37
private theorem check6_3 : sample.check ((6,37),6580) entries=true := by
  apply check_from_cache sample ((6,37),6580) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 47 6 38
private theorem check6_4 : sample.check ((6,38),6568) entries=true := by
  apply check_from_cache sample ((6,38),6568) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 47 6 39
private theorem check6_5 : sample.check ((6,39),6512) entries=true := by
  apply check_from_cache sample ((6,39),6512) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 47 6 40
private theorem check6_6 : sample.check ((6,40),6441) entries=true := by
  apply check_from_cache sample ((6,40),6441) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 47 6 41
private theorem check6_7 : sample.check ((6,41),6324) entries=true := by
  apply check_from_cache sample ((6,41),6324) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 47 6 42
private theorem check6_8 : sample.check ((6,42),6189) entries=true := by
  apply check_from_cache sample ((6,42),6189) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 47 6 43
private theorem check6_9 : sample.check ((6,43),6006) entries=true := by
  apply check_from_cache sample ((6,43),6006) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 47 6 44
private theorem check6_10 : sample.check ((6,44),5802) entries=true := by
  apply check_from_cache sample ((6,44),5802) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 47 6 45
private theorem check6_11 : sample.check ((6,45),5548) entries=true := by
  apply check_from_cache sample ((6,45),5548) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,34),6487) entries && (sample.check ((6,35),6538) entries && (sample.check ((6,36),6580) entries && (sample.check ((6,37),6580) entries && (sample.check ((6,38),6568) entries && (sample.check ((6,39),6512) entries && (sample.check ((6,40),6441) entries && (sample.check ((6,41),6324) entries && (sample.check ((6,42),6189) entries && (sample.check ((6,43),6006) entries && (sample.check ((6,44),5802) entries && (sample.check ((6,45),5548) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N47
