import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols6_0 : List Nat := columnHints% 50 5 36
private theorem check6_0 : sample.check ((5,36),7630) entries=true := by
  apply check_from_cache sample ((5,36),7630) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 50 5 37
private theorem check6_1 : sample.check ((5,37),7708) entries=true := by
  apply check_from_cache sample ((5,37),7708) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 50 5 38
private theorem check6_2 : sample.check ((5,38),7744) entries=true := by
  apply check_from_cache sample ((5,38),7744) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 50 5 39
private theorem check6_3 : sample.check ((5,39),7770) entries=true := by
  apply check_from_cache sample ((5,39),7770) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 50 5 40
private theorem check6_4 : sample.check ((5,40),7752) entries=true := by
  apply check_from_cache sample ((5,40),7752) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 50 5 41
private theorem check6_5 : sample.check ((5,41),7721) entries=true := by
  apply check_from_cache sample ((5,41),7721) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 50 5 42
private theorem check6_6 : sample.check ((5,42),7644) entries=true := by
  apply check_from_cache sample ((5,42),7644) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 50 5 43
private theorem check6_7 : sample.check ((5,43),7551) entries=true := by
  apply check_from_cache sample ((5,43),7551) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 50 5 44
private theorem check6_8 : sample.check ((5,44),7410) entries=true := by
  apply check_from_cache sample ((5,44),7410) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 50 5 45
private theorem check6_9 : sample.check ((5,45),7250) entries=true := by
  apply check_from_cache sample ((5,45),7250) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 50 5 46
private theorem check6_10 : sample.check ((5,46),7040) entries=true := by
  apply check_from_cache sample ((5,46),7040) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 50 5 47
private theorem check6_11 : sample.check ((5,47),6808) entries=true := by
  apply check_from_cache sample ((5,47),6808) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,36),7630) entries && (sample.check ((5,37),7708) entries && (sample.check ((5,38),7744) entries && (sample.check ((5,39),7770) entries && (sample.check ((5,40),7752) entries && (sample.check ((5,41),7721) entries && (sample.check ((5,42),7644) entries && (sample.check ((5,43),7551) entries && (sample.check ((5,44),7410) entries && (sample.check ((5,45),7250) entries && (sample.check ((5,46),7040) entries && (sample.check ((5,47),6808) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N50
