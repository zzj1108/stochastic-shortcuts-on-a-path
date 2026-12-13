import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private def cols6_0 : List Nat := columnHints% 27 5 18
private theorem check6_0 : sample.check ((5,18),1138) entries=true := by
  apply check_from_cache sample ((5,18),1138) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 27 5 19
private theorem check6_1 : sample.check ((5,19),1183) entries=true := by
  apply check_from_cache sample ((5,19),1183) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 27 5 20
private theorem check6_2 : sample.check ((5,20),1204) entries=true := by
  apply check_from_cache sample ((5,20),1204) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 27 5 21
private theorem check6_3 : sample.check ((5,21),1219) entries=true := by
  apply check_from_cache sample ((5,21),1219) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 27 5 22
private theorem check6_4 : sample.check ((5,22),1208) entries=true := by
  apply check_from_cache sample ((5,22),1208) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 27 5 23
private theorem check6_5 : sample.check ((5,23),1188) entries=true := by
  apply check_from_cache sample ((5,23),1188) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 27 5 24
private theorem check6_6 : sample.check ((5,24),1140) entries=true := by
  apply check_from_cache sample ((5,24),1140) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 27 5 25
private theorem check6_7 : sample.check ((5,25),1080) entries=true := by
  apply check_from_cache sample ((5,25),1080) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 27 5 26
private theorem check6_8 : sample.check ((5,26),990) entries=true := by
  apply check_from_cache sample ((5,26),990) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 27 6 14
private theorem check6_9 : sample.check ((6,14),822) entries=true := by
  apply check_from_cache sample ((6,14),822) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 27 6 15
private theorem check6_10 : sample.check ((6,15),908) entries=true := by
  apply check_from_cache sample ((6,15),908) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 27 6 16
private theorem check6_11 : sample.check ((6,16),995) entries=true := by
  apply check_from_cache sample ((6,16),995) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,18),1138) entries && (sample.check ((5,19),1183) entries && (sample.check ((5,20),1204) entries && (sample.check ((5,21),1219) entries && (sample.check ((5,22),1208) entries && (sample.check ((5,23),1188) entries && (sample.check ((5,24),1140) entries && (sample.check ((5,25),1080) entries && (sample.check ((5,26),990) entries && (sample.check ((6,14),822) entries && (sample.check ((6,15),908) entries && (sample.check ((6,16),995) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N27
