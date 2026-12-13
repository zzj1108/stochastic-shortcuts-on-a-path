import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols6_0 : List Nat := columnHints% 41 5 36
private theorem check6_0 : sample.check ((5,36),4120) entries=true := by
  apply check_from_cache sample ((5,36),4120) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 41 5 37
private theorem check6_1 : sample.check ((5,37),4009) entries=true := by
  apply check_from_cache sample ((5,37),4009) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 41 5 38
private theorem check6_2 : sample.check ((5,38),3856) entries=true := by
  apply check_from_cache sample ((5,38),3856) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 41 5 39
private theorem check6_3 : sample.check ((5,39),3684) entries=true := by
  apply check_from_cache sample ((5,39),3684) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 41 6 23
private theorem check6_4 : sample.check ((6,23),3528) entries=true := by
  apply check_from_cache sample ((6,23),3528) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 41 6 24
private theorem check6_5 : sample.check ((6,24),3699) entries=true := by
  apply check_from_cache sample ((6,24),3699) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 41 6 25
private theorem check6_6 : sample.check ((6,25),3840) entries=true := by
  apply check_from_cache sample ((6,25),3840) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 41 6 26
private theorem check6_7 : sample.check ((6,26),3981) entries=true := by
  apply check_from_cache sample ((6,26),3981) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 41 6 27
private theorem check6_8 : sample.check ((6,27),4090) entries=true := by
  apply check_from_cache sample ((6,27),4090) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 41 6 28
private theorem check6_9 : sample.check ((6,28),4196) entries=true := by
  apply check_from_cache sample ((6,28),4196) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 41 6 29
private theorem check6_10 : sample.check ((6,29),4268) entries=true := by
  apply check_from_cache sample ((6,29),4268) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 41 6 30
private theorem check6_11 : sample.check ((6,30),4334) entries=true := by
  apply check_from_cache sample ((6,30),4334) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,36),4120) entries && (sample.check ((5,37),4009) entries && (sample.check ((5,38),3856) entries && (sample.check ((5,39),3684) entries && (sample.check ((6,23),3528) entries && (sample.check ((6,24),3699) entries && (sample.check ((6,25),3840) entries && (sample.check ((6,26),3981) entries && (sample.check ((6,27),4090) entries && (sample.check ((6,28),4196) entries && (sample.check ((6,29),4268) entries && (sample.check ((6,30),4334) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N41
