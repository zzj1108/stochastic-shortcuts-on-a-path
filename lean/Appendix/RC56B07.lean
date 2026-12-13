import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols7_0 : List Nat := columnHints% 56 12 46
private theorem check7_0 : sample.check ((12,46),11418) entries=true := by
  apply check_from_cache sample ((12,46),11418) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 56 12 47
private theorem check7_1 : sample.check ((12,47),11322) entries=true := by
  apply check_from_cache sample ((12,47),11322) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 56 12 48
private theorem check7_2 : sample.check ((12,48),11205) entries=true := by
  apply check_from_cache sample ((12,48),11205) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 56 12 49
private theorem check7_3 : sample.check ((12,49),11028) entries=true := by
  apply check_from_cache sample ((12,49),11028) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_4 : sample.check ((12,50),10827) entries=true := by decide +kernel
private def cols7_5 : List Nat := columnHints% 56 13 39
private theorem check7_5 : sample.check ((13,39),10920) entries=true := by
  apply check_from_cache sample ((13,39),10920) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 56 13 40
private theorem check7_6 : sample.check ((13,40),11076) entries=true := by
  apply check_from_cache sample ((13,40),11076) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 56 13 41
private theorem check7_7 : sample.check ((13,41),11221) entries=true := by
  apply check_from_cache sample ((13,41),11221) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 56 13 42
private theorem check7_8 : sample.check ((13,42),11312) entries=true := by
  apply check_from_cache sample ((13,42),11312) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 56 13 43
private theorem check7_9 : sample.check ((13,43),11389) entries=true := by
  apply check_from_cache sample ((13,43),11389) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 56 13 44
private theorem check7_10 : sample.check ((13,44),11410) entries=true := by
  apply check_from_cache sample ((13,44),11410) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 56 13 45
private theorem check7_11 : sample.check ((13,45),11414) entries=true := by
  apply check_from_cache sample ((13,45),11414) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,46),11418) entries && (sample.check ((12,47),11322) entries && (sample.check ((12,48),11205) entries && (sample.check ((12,49),11028) entries && (sample.check ((12,50),10827) entries && (sample.check ((13,39),10920) entries && (sample.check ((13,40),11076) entries && (sample.check ((13,41),11221) entries && (sample.check ((13,42),11312) entries && (sample.check ((13,43),11389) entries && (sample.check ((13,44),11410) entries && (sample.check ((13,45),11414) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N56
