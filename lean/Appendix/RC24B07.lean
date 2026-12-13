import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols7_0 : List Nat := columnHints% 24 5 23
private theorem check7_0 : sample.check ((5,23),690) entries=true := by
  apply check_from_cache sample ((5,23),690) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 24 6 11
private theorem check7_1 : sample.check ((6,11),404) entries=true := by
  apply check_from_cache sample ((6,11),404) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 24 6 12
private theorem check7_2 : sample.check ((6,12),497) entries=true := by
  apply check_from_cache sample ((6,12),497) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 24 6 13
private theorem check7_3 : sample.check ((6,13),572) entries=true := by
  apply check_from_cache sample ((6,13),572) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 24 6 14
private theorem check7_4 : sample.check ((6,14),648) entries=true := by
  apply check_from_cache sample ((6,14),648) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 24 6 15
private theorem check7_5 : sample.check ((6,15),704) entries=true := by
  apply check_from_cache sample ((6,15),704) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 24 6 16
private theorem check7_6 : sample.check ((6,16),758) entries=true := by
  apply check_from_cache sample ((6,16),758) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 24 6 17
private theorem check7_7 : sample.check ((6,17),790) entries=true := by
  apply check_from_cache sample ((6,17),790) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 24 6 18
private theorem check7_8 : sample.check ((6,18),817) entries=true := by
  apply check_from_cache sample ((6,18),817) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 24 6 19
private theorem check7_9 : sample.check ((6,19),820) entries=true := by
  apply check_from_cache sample ((6,19),820) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 24 6 20
private theorem check7_10 : sample.check ((6,20),815) entries=true := by
  apply check_from_cache sample ((6,20),815) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 24 6 21
private theorem check7_11 : sample.check ((6,21),784) entries=true := by
  apply check_from_cache sample ((6,21),784) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,23),690) entries && (sample.check ((6,11),404) entries && (sample.check ((6,12),497) entries && (sample.check ((6,13),572) entries && (sample.check ((6,14),648) entries && (sample.check ((6,15),704) entries && (sample.check ((6,16),758) entries && (sample.check ((6,17),790) entries && (sample.check ((6,18),817) entries && (sample.check ((6,19),820) entries && (sample.check ((6,20),815) entries && (sample.check ((6,21),784) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N24
