import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols7_0 : List Nat := columnHints% 20 5 12
private theorem check7_0 : sample.check ((5,12),374) entries=true := by
  apply check_from_cache sample ((5,12),374) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 20 5 13
private theorem check7_1 : sample.check ((5,13),416) entries=true := by
  apply check_from_cache sample ((5,13),416) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 20 5 14
private theorem check7_2 : sample.check ((5,14),440) entries=true := by
  apply check_from_cache sample ((5,14),440) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 20 5 15
private theorem check7_3 : sample.check ((5,15),460) entries=true := by
  apply check_from_cache sample ((5,15),460) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 20 5 16
private theorem check7_4 : sample.check ((5,16),460) entries=true := by
  apply check_from_cache sample ((5,16),460) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 20 5 17
private theorem check7_5 : sample.check ((5,17),453) entries=true := by
  apply check_from_cache sample ((5,17),453) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 20 5 18
private theorem check7_6 : sample.check ((5,18),424) entries=true := by
  apply check_from_cache sample ((5,18),424) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 20 5 19
private theorem check7_7 : sample.check ((5,19),385) entries=true := by
  apply check_from_cache sample ((5,19),385) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 20 6 8
private theorem check7_8 : sample.check ((6,8),84) entries=true := by
  apply check_from_cache sample ((6,8),84) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 20 6 9
private theorem check7_9 : sample.check ((6,9),154) entries=true := by
  apply check_from_cache sample ((6,9),154) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 20 6 10
private theorem check7_10 : sample.check ((6,10),227) entries=true := by
  apply check_from_cache sample ((6,10),227) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 20 6 11
private theorem check7_11 : sample.check ((6,11),284) entries=true := by
  apply check_from_cache sample ((6,11),284) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,12),374) entries && (sample.check ((5,13),416) entries && (sample.check ((5,14),440) entries && (sample.check ((5,15),460) entries && (sample.check ((5,16),460) entries && (sample.check ((5,17),453) entries && (sample.check ((5,18),424) entries && (sample.check ((5,19),385) entries && (sample.check ((6,8),84) entries && (sample.check ((6,9),154) entries && (sample.check ((6,10),227) entries && (sample.check ((6,11),284) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N20
