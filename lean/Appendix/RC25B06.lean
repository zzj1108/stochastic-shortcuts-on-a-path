import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols6_0 : List Nat := columnHints% 25 5 19
private theorem check6_0 : sample.check ((5,19),955) entries=true := by
  apply check_from_cache sample ((5,19),955) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 25 5 20
private theorem check6_1 : sample.check ((5,20),952) entries=true := by
  apply check_from_cache sample ((5,20),952) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 25 5 21
private theorem check6_2 : sample.check ((5,21),941) entries=true := by
  apply check_from_cache sample ((5,21),941) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 25 5 22
private theorem check6_3 : sample.check ((5,22),904) entries=true := by
  apply check_from_cache sample ((5,22),904) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 25 5 23
private theorem check6_4 : sample.check ((5,23),856) entries=true := by
  apply check_from_cache sample ((5,23),856) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 25 5 24
private theorem check6_5 : sample.check ((5,24),780) entries=true := by
  apply check_from_cache sample ((5,24),780) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 25 6 13
private theorem check6_6 : sample.check ((6,13),620) entries=true := by
  apply check_from_cache sample ((6,13),620) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 25 6 14
private theorem check6_7 : sample.check ((6,14),706) entries=true := by
  apply check_from_cache sample ((6,14),706) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 25 6 15
private theorem check6_8 : sample.check ((6,15),772) entries=true := by
  apply check_from_cache sample ((6,15),772) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 25 6 16
private theorem check6_9 : sample.check ((6,16),837) entries=true := by
  apply check_from_cache sample ((6,16),837) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 25 6 17
private theorem check6_10 : sample.check ((6,17),880) entries=true := by
  apply check_from_cache sample ((6,17),880) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 25 6 18
private theorem check6_11 : sample.check ((6,18),919) entries=true := by
  apply check_from_cache sample ((6,18),919) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,19),955) entries && (sample.check ((5,20),952) entries && (sample.check ((5,21),941) entries && (sample.check ((5,22),904) entries && (sample.check ((5,23),856) entries && (sample.check ((5,24),780) entries && (sample.check ((6,13),620) entries && (sample.check ((6,14),706) entries && (sample.check ((6,15),772) entries && (sample.check ((6,16),837) entries && (sample.check ((6,17),880) entries && (sample.check ((6,18),919) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N25
