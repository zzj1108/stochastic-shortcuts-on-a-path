import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols19_0 : List Nat := columnHints% 44 12 36
private theorem check19_0 : sample.check ((12,36),5318) entries=true := by
  apply check_from_cache sample ((12,36),5318) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 44 12 37
private theorem check19_1 : sample.check ((12,37),5264) entries=true := by
  apply check_from_cache sample ((12,37),5264) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 44 12 38
private theorem check19_2 : sample.check ((12,38),5192) entries=true := by
  apply check_from_cache sample ((12,38),5192) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_3 : List Nat := columnHints% 44 12 39
private theorem check19_3 : sample.check ((12,39),5070) entries=true := by
  apply check_from_cache sample ((12,39),5070) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 44 12 40
private theorem check19_4 : sample.check ((12,40),4927) entries=true := by
  apply check_from_cache sample ((12,40),4927) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 44 12 41
private theorem check19_5 : sample.check ((12,41),4732) entries=true := by
  apply check_from_cache sample ((12,41),4732) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 44 12 42
private theorem check19_6 : sample.check ((12,42),4513) entries=true := by
  apply check_from_cache sample ((12,42),4513) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_7 : sample.check ((12,43),4240) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((13,27),4265) entries=true := by decide +kernel
private def cols19_9 : List Nat := columnHints% 44 13 28
private theorem check19_9 : sample.check ((13,28),4466) entries=true := by
  apply check_from_cache sample ((13,28),4466) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 44 13 29
private theorem check19_10 : sample.check ((13,29),4662) entries=true := by
  apply check_from_cache sample ((13,29),4662) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 44 13 30
private theorem check19_11 : sample.check ((13,30),4816) entries=true := by
  apply check_from_cache sample ((13,30),4816) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,36),5318) entries && (sample.check ((12,37),5264) entries && (sample.check ((12,38),5192) entries && (sample.check ((12,39),5070) entries && (sample.check ((12,40),4927) entries && (sample.check ((12,41),4732) entries && (sample.check ((12,42),4513) entries && (sample.check ((12,43),4240) entries && (sample.check ((13,27),4265) entries && (sample.check ((13,28),4466) entries && (sample.check ((13,29),4662) entries && (sample.check ((13,30),4816) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N44
