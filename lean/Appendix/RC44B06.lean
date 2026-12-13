import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols6_0 : List Nat := columnHints% 44 4 36
private theorem check6_0 : sample.check ((4,36),5180) entries=true := by
  apply check_from_cache sample ((4,36),5180) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 44 4 37
private theorem check6_1 : sample.check ((4,37),5120) entries=true := by
  apply check_from_cache sample ((4,37),5120) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 44 4 38
private theorem check6_2 : sample.check ((4,38),5046) entries=true := by
  apply check_from_cache sample ((4,38),5046) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 44 4 39
private theorem check6_3 : sample.check ((4,39),4930) entries=true := by
  apply check_from_cache sample ((4,39),4930) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 44 4 40
private theorem check6_4 : sample.check ((4,40),4797) entries=true := by
  apply check_from_cache sample ((4,40),4797) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 44 4 41
private theorem check6_5 : sample.check ((4,41),4620) entries=true := by
  apply check_from_cache sample ((4,41),4620) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 44 4 42
private theorem check6_6 : sample.check ((4,42),4423) entries=true := by
  apply check_from_cache sample ((4,42),4423) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 44 4 43
private theorem check6_7 : sample.check ((4,43),4180) entries=true := by
  apply check_from_cache sample ((4,43),4180) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 44 5 24
private theorem check6_8 : sample.check ((5,24),4200) entries=true := by
  apply check_from_cache sample ((5,24),4200) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 44 5 25
private theorem check6_9 : sample.check ((5,25),4395) entries=true := by
  apply check_from_cache sample ((5,25),4395) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 44 5 26
private theorem check6_10 : sample.check ((5,26),4560) entries=true := by
  apply check_from_cache sample ((5,26),4560) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 44 5 27
private theorem check6_11 : sample.check ((5,27),4727) entries=true := by
  apply check_from_cache sample ((5,27),4727) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,36),5180) entries && (sample.check ((4,37),5120) entries && (sample.check ((4,38),5046) entries && (sample.check ((4,39),4930) entries && (sample.check ((4,40),4797) entries && (sample.check ((4,41),4620) entries && (sample.check ((4,42),4423) entries && (sample.check ((4,43),4180) entries && (sample.check ((5,24),4200) entries && (sample.check ((5,25),4395) entries && (sample.check ((5,26),4560) entries && (sample.check ((5,27),4727) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N44
