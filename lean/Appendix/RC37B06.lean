import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols6_0 : List Nat := columnHints% 37 5 26
private theorem check6_0 : sample.check ((5,26),3090) entries=true := by
  apply check_from_cache sample ((5,26),3090) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 37 5 27
private theorem check6_1 : sample.check ((5,27),3145) entries=true := by
  apply check_from_cache sample ((5,27),3145) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 37 5 28
private theorem check6_2 : sample.check ((5,28),3168) entries=true := by
  apply check_from_cache sample ((5,28),3168) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 37 5 29
private theorem check6_3 : sample.check ((5,29),3183) entries=true := by
  apply check_from_cache sample ((5,29),3183) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 37 5 30
private theorem check6_4 : sample.check ((5,30),3164) entries=true := by
  apply check_from_cache sample ((5,30),3164) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 37 5 31
private theorem check6_5 : sample.check ((5,31),3134) entries=true := by
  apply check_from_cache sample ((5,31),3134) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 37 5 32
private theorem check6_6 : sample.check ((5,32),3068) entries=true := by
  apply check_from_cache sample ((5,32),3068) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 37 5 33
private theorem check6_7 : sample.check ((5,33),2988) entries=true := by
  apply check_from_cache sample ((5,33),2988) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 37 5 34
private theorem check6_8 : sample.check ((5,34),2870) entries=true := by
  apply check_from_cache sample ((5,34),2870) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 37 5 35
private theorem check6_9 : sample.check ((5,35),2735) entries=true := by
  apply check_from_cache sample ((5,35),2735) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 37 5 36
private theorem check6_10 : sample.check ((5,36),2560) entries=true := by
  apply check_from_cache sample ((5,36),2560) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 37 6 20
private theorem check6_11 : sample.check ((6,20),2466) entries=true := by
  apply check_from_cache sample ((6,20),2466) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,26),3090) entries && (sample.check ((5,27),3145) entries && (sample.check ((5,28),3168) entries && (sample.check ((5,29),3183) entries && (sample.check ((5,30),3164) entries && (sample.check ((5,31),3134) entries && (sample.check ((5,32),3068) entries && (sample.check ((5,33),2988) entries && (sample.check ((5,34),2870) entries && (sample.check ((5,35),2735) entries && (sample.check ((5,36),2560) entries && (sample.check ((6,20),2466) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N37
