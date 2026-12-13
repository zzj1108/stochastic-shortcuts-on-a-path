import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols6_0 : List Nat := columnHints% 40 4 27
private theorem check6_0 : sample.check ((4,27),3740) entries=true := by
  apply check_from_cache sample ((4,27),3740) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 40 4 28
private theorem check6_1 : sample.check ((4,28),3822) entries=true := by
  apply check_from_cache sample ((4,28),3822) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 40 4 29
private theorem check6_2 : sample.check ((4,29),3872) entries=true := by
  apply check_from_cache sample ((4,29),3872) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 40 4 30
private theorem check6_3 : sample.check ((4,30),3916) entries=true := by
  apply check_from_cache sample ((4,30),3916) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 40 4 31
private theorem check6_4 : sample.check ((4,31),3926) entries=true := by
  apply check_from_cache sample ((4,31),3926) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 40 4 32
private theorem check6_5 : sample.check ((4,32),3927) entries=true := by
  apply check_from_cache sample ((4,32),3927) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 40 4 33
private theorem check6_6 : sample.check ((4,33),3892) entries=true := by
  apply check_from_cache sample ((4,33),3892) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 40 4 34
private theorem check6_7 : sample.check ((4,34),3845) entries=true := by
  apply check_from_cache sample ((4,34),3845) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 40 4 35
private theorem check6_8 : sample.check ((4,35),3760) entries=true := by
  apply check_from_cache sample ((4,35),3760) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 40 4 36
private theorem check6_9 : sample.check ((4,36),3660) entries=true := by
  apply check_from_cache sample ((4,36),3660) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 40 4 37
private theorem check6_10 : sample.check ((4,37),3520) entries=true := by
  apply check_from_cache sample ((4,37),3520) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 40 4 38
private theorem check6_11 : sample.check ((4,38),3362) entries=true := by
  apply check_from_cache sample ((4,38),3362) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,27),3740) entries && (sample.check ((4,28),3822) entries && (sample.check ((4,29),3872) entries && (sample.check ((4,30),3916) entries && (sample.check ((4,31),3926) entries && (sample.check ((4,32),3927) entries && (sample.check ((4,33),3892) entries && (sample.check ((4,34),3845) entries && (sample.check ((4,35),3760) entries && (sample.check ((4,36),3660) entries && (sample.check ((4,37),3520) entries && (sample.check ((4,38),3362) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N40
