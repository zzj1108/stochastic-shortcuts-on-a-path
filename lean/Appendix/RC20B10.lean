import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols10_0 : List Nat := columnHints% 20 8 15
private theorem check10_0 : sample.check ((8,15),356) entries=true := by
  apply check_from_cache sample ((8,15),356) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 20 8 16
private theorem check10_1 : sample.check ((8,16),374) entries=true := by
  apply check_from_cache sample ((8,16),374) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 20 8 17
private theorem check10_2 : sample.check ((8,17),368) entries=true := by
  apply check_from_cache sample ((8,17),368) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 20 8 18
private theorem check10_3 : sample.check ((8,18),352) entries=true := by
  apply check_from_cache sample ((8,18),352) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 20 8 19
private theorem check10_4 : sample.check ((8,19),310) entries=true := by
  apply check_from_cache sample ((8,19),310) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_5 : sample.check ((9,11),90) entries=true := by decide +kernel
private theorem check10_6 : sample.check ((9,12),160) entries=true := by decide +kernel
private def cols10_7 : List Nat := columnHints% 20 9 13
private theorem check10_7 : sample.check ((9,13),227) entries=true := by
  apply check_from_cache sample ((9,13),227) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 20 9 14
private theorem check10_8 : sample.check ((9,14),272) entries=true := by
  apply check_from_cache sample ((9,14),272) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 20 9 15
private theorem check10_9 : sample.check ((9,15),311) entries=true := by
  apply check_from_cache sample ((9,15),311) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 20 9 16
private theorem check10_10 : sample.check ((9,16),326) entries=true := by
  apply check_from_cache sample ((9,16),326) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 20 9 17
private theorem check10_11 : sample.check ((9,17),332) entries=true := by
  apply check_from_cache sample ((9,17),332) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,15),356) entries && (sample.check ((8,16),374) entries && (sample.check ((8,17),368) entries && (sample.check ((8,18),352) entries && (sample.check ((8,19),310) entries && (sample.check ((9,11),90) entries && (sample.check ((9,12),160) entries && (sample.check ((9,13),227) entries && (sample.check ((9,14),272) entries && (sample.check ((9,15),311) entries && (sample.check ((9,16),326) entries && (sample.check ((9,17),332) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N20
