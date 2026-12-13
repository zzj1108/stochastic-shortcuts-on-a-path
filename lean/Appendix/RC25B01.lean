import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols1_0 : List Nat := columnHints% 25 1 12
private theorem check1_0 : sample.check ((1,12),580) entries=true := by
  apply check_from_cache sample ((1,12),580) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 25 1 13
private theorem check1_1 : sample.check ((1,13),644) entries=true := by
  apply check_from_cache sample ((1,13),644) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 25 1 14
private theorem check1_2 : sample.check ((1,14),694) entries=true := by
  apply check_from_cache sample ((1,14),694) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 25 1 15
private theorem check1_3 : sample.check ((1,15),747) entries=true := by
  apply check_from_cache sample ((1,15),747) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 25 1 16
private theorem check1_4 : sample.check ((1,16),784) entries=true := by
  apply check_from_cache sample ((1,16),784) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 25 1 17
private theorem check1_5 : sample.check ((1,17),821) entries=true := by
  apply check_from_cache sample ((1,17),821) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 25 1 18
private theorem check1_6 : sample.check ((1,18),840) entries=true := by
  apply check_from_cache sample ((1,18),840) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 25 1 19
private theorem check1_7 : sample.check ((1,19),856) entries=true := by
  apply check_from_cache sample ((1,19),856) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 25 1 20
private theorem check1_8 : sample.check ((1,20),852) entries=true := by
  apply check_from_cache sample ((1,20),852) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 25 1 21
private theorem check1_9 : sample.check ((1,21),842) entries=true := by
  apply check_from_cache sample ((1,21),842) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 25 1 22
private theorem check1_10 : sample.check ((1,22),810) entries=true := by
  apply check_from_cache sample ((1,22),810) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 25 1 23
private theorem check1_11 : sample.check ((1,23),769) entries=true := by
  apply check_from_cache sample ((1,23),769) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,12),580) entries && (sample.check ((1,13),644) entries && (sample.check ((1,14),694) entries && (sample.check ((1,15),747) entries && (sample.check ((1,16),784) entries && (sample.check ((1,17),821) entries && (sample.check ((1,18),840) entries && (sample.check ((1,19),856) entries && (sample.check ((1,20),852) entries && (sample.check ((1,21),842) entries && (sample.check ((1,22),810) entries && (sample.check ((1,23),769) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N25
