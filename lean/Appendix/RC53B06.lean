import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols6_0 : List Nat := columnHints% 53 6 50
private theorem check6_0 : sample.check ((6,50),8183) entries=true := by
  apply check_from_cache sample ((6,50),8183) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 53 7 32
private theorem check6_1 : sample.check ((7,32),8300) entries=true := by
  apply check_from_cache sample ((7,32),8300) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 53 7 33
private theorem check6_2 : sample.check ((7,33),8538) entries=true := by
  apply check_from_cache sample ((7,33),8538) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 53 7 34
private theorem check6_3 : sample.check ((7,34),8736) entries=true := by
  apply check_from_cache sample ((7,34),8736) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 53 7 35
private theorem check6_4 : sample.check ((7,35),8932) entries=true := by
  apply check_from_cache sample ((7,35),8932) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 53 7 36
private theorem check6_5 : sample.check ((7,36),9086) entries=true := by
  apply check_from_cache sample ((7,36),9086) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 53 7 37
private theorem check6_6 : sample.check ((7,37),9235) entries=true := by
  apply check_from_cache sample ((7,37),9235) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 53 7 38
private theorem check6_7 : sample.check ((7,38),9340) entries=true := by
  apply check_from_cache sample ((7,38),9340) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 53 7 39
private theorem check6_8 : sample.check ((7,39),9437) entries=true := by
  apply check_from_cache sample ((7,39),9437) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 53 7 40
private theorem check6_9 : sample.check ((7,40),9488) entries=true := by
  apply check_from_cache sample ((7,40),9488) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 53 7 41
private theorem check6_10 : sample.check ((7,41),9528) entries=true := by
  apply check_from_cache sample ((7,41),9528) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 53 7 42
private theorem check6_11 : sample.check ((7,42),9520) entries=true := by
  apply check_from_cache sample ((7,42),9520) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,50),8183) entries && (sample.check ((7,32),8300) entries && (sample.check ((7,33),8538) entries && (sample.check ((7,34),8736) entries && (sample.check ((7,35),8932) entries && (sample.check ((7,36),9086) entries && (sample.check ((7,37),9235) entries && (sample.check ((7,38),9340) entries && (sample.check ((7,39),9437) entries && (sample.check ((7,40),9488) entries && (sample.check ((7,41),9528) entries && (sample.check ((7,42),9520) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N53
