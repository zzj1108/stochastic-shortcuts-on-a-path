import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols2_0 : List Nat := columnHints% 26 1 23
private theorem check2_0 : sample.check ((1,23),911) entries=true := by
  apply check_from_cache sample ((1,23),911) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 26 1 24
private theorem check2_1 : sample.check ((1,24),858) entries=true := by
  apply check_from_cache sample ((1,24),858) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 26 1 25
private theorem check2_2 : sample.check ((1,25),794) entries=true := by
  apply check_from_cache sample ((1,25),794) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 26 2 11
private theorem check2_3 : sample.check ((2,11),584) entries=true := by
  apply check_from_cache sample ((2,11),584) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 26 2 12
private theorem check2_4 : sample.check ((2,12),664) entries=true := by
  apply check_from_cache sample ((2,12),664) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 26 2 13
private theorem check2_5 : sample.check ((2,13),730) entries=true := by
  apply check_from_cache sample ((2,13),730) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 26 2 14
private theorem check2_6 : sample.check ((2,14),801) entries=true := by
  apply check_from_cache sample ((2,14),801) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 26 2 15
private theorem check2_7 : sample.check ((2,15),856) entries=true := by
  apply check_from_cache sample ((2,15),856) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 26 2 16
private theorem check2_8 : sample.check ((2,16),913) entries=true := by
  apply check_from_cache sample ((2,16),913) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 26 2 17
private theorem check2_9 : sample.check ((2,17),952) entries=true := by
  apply check_from_cache sample ((2,17),952) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 26 2 18
private theorem check2_10 : sample.check ((2,18),990) entries=true := by
  apply check_from_cache sample ((2,18),990) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 26 2 19
private theorem check2_11 : sample.check ((2,19),1008) entries=true := by
  apply check_from_cache sample ((2,19),1008) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,23),911) entries && (sample.check ((1,24),858) entries && (sample.check ((1,25),794) entries && (sample.check ((2,11),584) entries && (sample.check ((2,12),664) entries && (sample.check ((2,13),730) entries && (sample.check ((2,14),801) entries && (sample.check ((2,15),856) entries && (sample.check ((2,16),913) entries && (sample.check ((2,17),952) entries && (sample.check ((2,18),990) entries && (sample.check ((2,19),1008) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N26
