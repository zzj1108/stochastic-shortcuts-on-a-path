import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols6_0 : List Nat := columnHints% 36 5 32
private theorem check6_0 : sample.check ((5,32),2756) entries=true := by
  apply check_from_cache sample ((5,32),2756) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 36 5 33
private theorem check6_1 : sample.check ((5,33),2657) entries=true := by
  apply check_from_cache sample ((5,33),2657) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 36 5 34
private theorem check6_2 : sample.check ((5,34),2520) entries=true := by
  apply check_from_cache sample ((5,34),2520) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 36 5 35
private theorem check6_3 : sample.check ((5,35),2365) entries=true := by
  apply check_from_cache sample ((5,35),2365) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 36 6 20
private theorem check6_4 : sample.check ((6,20),2339) entries=true := by
  apply check_from_cache sample ((6,20),2339) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 36 6 21
private theorem check6_5 : sample.check ((6,21),2464) entries=true := by
  apply check_from_cache sample ((6,21),2464) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 36 6 22
private theorem check6_6 : sample.check ((6,22),2590) entries=true := by
  apply check_from_cache sample ((6,22),2590) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 36 6 23
private theorem check6_7 : sample.check ((6,23),2688) entries=true := by
  apply check_from_cache sample ((6,23),2688) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 36 6 24
private theorem check6_8 : sample.check ((6,24),2784) entries=true := by
  apply check_from_cache sample ((6,24),2784) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 36 6 25
private theorem check6_9 : sample.check ((6,25),2850) entries=true := by
  apply check_from_cache sample ((6,25),2850) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 36 6 26
private theorem check6_10 : sample.check ((6,26),2911) entries=true := by
  apply check_from_cache sample ((6,26),2911) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 36 6 27
private theorem check6_11 : sample.check ((6,27),2940) entries=true := by
  apply check_from_cache sample ((6,27),2940) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,32),2756) entries && (sample.check ((5,33),2657) entries && (sample.check ((5,34),2520) entries && (sample.check ((5,35),2365) entries && (sample.check ((6,20),2339) entries && (sample.check ((6,21),2464) entries && (sample.check ((6,22),2590) entries && (sample.check ((6,23),2688) entries && (sample.check ((6,24),2784) entries && (sample.check ((6,25),2850) entries && (sample.check ((6,26),2911) entries && (sample.check ((6,27),2940) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N36
