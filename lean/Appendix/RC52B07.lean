import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private theorem check7_0 : sample.check ((12,46),8678) entries=true := by decide +kernel
private def cols7_1 : List Nat := columnHints% 52 13 37
private theorem check7_1 : sample.check ((13,37),8724) entries=true := by
  apply check_from_cache sample ((13,37),8724) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 52 13 38
private theorem check7_2 : sample.check ((13,38),8840) entries=true := by
  apply check_from_cache sample ((13,38),8840) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 52 13 39
private theorem check7_3 : sample.check ((13,39),8944) entries=true := by
  apply check_from_cache sample ((13,39),8944) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 52 13 40
private theorem check7_4 : sample.check ((13,40),8996) entries=true := by
  apply check_from_cache sample ((13,40),8996) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 52 13 41
private theorem check7_5 : sample.check ((13,41),9033) entries=true := by
  apply check_from_cache sample ((13,41),9033) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 52 13 42
private theorem check7_6 : sample.check ((13,42),9016) entries=true := by
  apply check_from_cache sample ((13,42),9016) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 52 13 43
private theorem check7_7 : sample.check ((13,43),8981) entries=true := by
  apply check_from_cache sample ((13,43),8981) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 52 13 44
private theorem check7_8 : sample.check ((13,44),8890) entries=true := by
  apply check_from_cache sample ((13,44),8890) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_9 : sample.check ((13,45),8778) entries=true := by decide +kernel
private theorem check7_10 : sample.check ((13,46),8608) entries=true := by decide +kernel
private theorem check7_11 : sample.check ((14,37),8580) entries=true := by decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,46),8678) entries && (sample.check ((13,37),8724) entries && (sample.check ((13,38),8840) entries && (sample.check ((13,39),8944) entries && (sample.check ((13,40),8996) entries && (sample.check ((13,41),9033) entries && (sample.check ((13,42),9016) entries && (sample.check ((13,43),8981) entries && (sample.check ((13,44),8890) entries && (sample.check ((13,45),8778) entries && (sample.check ((13,46),8608) entries && (sample.check ((14,37),8580) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N52
