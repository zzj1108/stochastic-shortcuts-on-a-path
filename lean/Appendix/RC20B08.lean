import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols8_0 : List Nat := columnHints% 20 6 12
private theorem check8_0 : sample.check ((6,12),341) entries=true := by
  apply check_from_cache sample ((6,12),341) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 20 6 13
private theorem check8_1 : sample.check ((6,13),380) entries=true := by
  apply check_from_cache sample ((6,13),380) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 20 6 14
private theorem check8_2 : sample.check ((6,14),416) entries=true := by
  apply check_from_cache sample ((6,14),416) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 20 6 15
private theorem check8_3 : sample.check ((6,15),432) entries=true := by
  apply check_from_cache sample ((6,15),432) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 20 6 16
private theorem check8_4 : sample.check ((6,16),442) entries=true := by
  apply check_from_cache sample ((6,16),442) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 20 6 17
private theorem check8_5 : sample.check ((6,17),430) entries=true := by
  apply check_from_cache sample ((6,17),430) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 20 6 18
private theorem check8_6 : sample.check ((6,18),409) entries=true := by
  apply check_from_cache sample ((6,18),409) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 20 6 19
private theorem check8_7 : sample.check ((6,19),364) entries=true := by
  apply check_from_cache sample ((6,19),364) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_8 : sample.check ((7,9),88) entries=true := by decide +kernel
private def cols8_9 : List Nat := columnHints% 20 7 10
private theorem check8_9 : sample.check ((7,10),160) entries=true := by
  apply check_from_cache sample ((7,10),160) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 20 7 11
private theorem check8_10 : sample.check ((7,11),233) entries=true := by
  apply check_from_cache sample ((7,11),233) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 20 7 12
private theorem check8_11 : sample.check ((7,12),288) entries=true := by
  apply check_from_cache sample ((7,12),288) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,12),341) entries && (sample.check ((6,13),380) entries && (sample.check ((6,14),416) entries && (sample.check ((6,15),432) entries && (sample.check ((6,16),442) entries && (sample.check ((6,17),430) entries && (sample.check ((6,18),409) entries && (sample.check ((6,19),364) entries && (sample.check ((7,9),88) entries && (sample.check ((7,10),160) entries && (sample.check ((7,11),233) entries && (sample.check ((7,12),288) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N20
