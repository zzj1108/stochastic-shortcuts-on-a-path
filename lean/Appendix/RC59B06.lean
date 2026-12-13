import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols6_0 : List Nat := columnHints% 59 7 52
private theorem check6_0 : sample.check ((7,52),12474) entries=true := by
  apply check_from_cache sample ((7,52),12474) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 59 7 53
private theorem check6_1 : sample.check ((7,53),12247) entries=true := by
  apply check_from_cache sample ((7,53),12247) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 59 7 54
private theorem check6_2 : sample.check ((7,54),11960) entries=true := by
  apply check_from_cache sample ((7,54),11960) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 59 7 55
private theorem check6_3 : sample.check ((7,55),11647) entries=true := by
  apply check_from_cache sample ((7,55),11647) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 59 8 36
private theorem check6_4 : sample.check ((8,36),11647) entries=true := by
  apply check_from_cache sample ((8,36),11647) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 59 8 37
private theorem check6_5 : sample.check ((8,37),11914) entries=true := by
  apply check_from_cache sample ((8,37),11914) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 59 8 38
private theorem check6_6 : sample.check ((8,38),12180) entries=true := by
  apply check_from_cache sample ((8,38),12180) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 59 8 39
private theorem check6_7 : sample.check ((8,39),12400) entries=true := by
  apply check_from_cache sample ((8,39),12400) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 59 8 40
private theorem check6_8 : sample.check ((8,40),12616) entries=true := by
  apply check_from_cache sample ((8,40),12616) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 59 8 41
private theorem check6_9 : sample.check ((8,41),12784) entries=true := by
  apply check_from_cache sample ((8,41),12784) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 59 8 42
private theorem check6_10 : sample.check ((8,42),12945) entries=true := by
  apply check_from_cache sample ((8,42),12945) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 59 8 43
private theorem check6_11 : sample.check ((8,43),13056) entries=true := by
  apply check_from_cache sample ((8,43),13056) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,52),12474) entries && (sample.check ((7,53),12247) entries && (sample.check ((7,54),11960) entries && (sample.check ((7,55),11647) entries && (sample.check ((8,36),11647) entries && (sample.check ((8,37),11914) entries && (sample.check ((8,38),12180) entries && (sample.check ((8,39),12400) entries && (sample.check ((8,40),12616) entries && (sample.check ((8,41),12784) entries && (sample.check ((8,42),12945) entries && (sample.check ((8,43),13056) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N59
