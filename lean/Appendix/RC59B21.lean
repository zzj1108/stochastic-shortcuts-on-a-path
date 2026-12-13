import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols21_0 : List Nat := columnHints% 59 17 42
private theorem check21_0 : sample.check ((17,42),12404) entries=true := by
  apply check_from_cache sample ((17,42),12404) cols21_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_1 : List Nat := columnHints% 59 17 43
private theorem check21_1 : sample.check ((17,43),12602) entries=true := by
  apply check_from_cache sample ((17,43),12602) cols21_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_2 : List Nat := columnHints% 59 17 44
private theorem check21_2 : sample.check ((17,44),12740) entries=true := by
  apply check_from_cache sample ((17,44),12740) cols21_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_3 : List Nat := columnHints% 59 17 45
private theorem check21_3 : sample.check ((17,45),12862) entries=true := by
  apply check_from_cache sample ((17,45),12862) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 59 17 46
private theorem check21_4 : sample.check ((17,46),12922) entries=true := by
  apply check_from_cache sample ((17,46),12922) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 59 17 47
private theorem check21_5 : sample.check ((17,47),12963) entries=true := by
  apply check_from_cache sample ((17,47),12963) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 59 17 48
private theorem check21_6 : sample.check ((17,48),12940) entries=true := by
  apply check_from_cache sample ((17,48),12940) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 59 17 49
private theorem check21_7 : sample.check ((17,49),12895) entries=true := by
  apply check_from_cache sample ((17,49),12895) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_8 : List Nat := columnHints% 59 17 50
private theorem check21_8 : sample.check ((17,50),12784) entries=true := by
  apply check_from_cache sample ((17,50),12784) cols21_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_9 : List Nat := columnHints% 59 17 51
private theorem check21_9 : sample.check ((17,51),12648) entries=true := by
  apply check_from_cache sample ((17,51),12648) cols21_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_10 : List Nat := columnHints% 59 17 52
private theorem check21_10 : sample.check ((17,52),12444) entries=true := by
  apply check_from_cache sample ((17,52),12444) cols21_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check21_11 : sample.check ((17,53),12212) entries=true := by decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,42),12404) entries && (sample.check ((17,43),12602) entries && (sample.check ((17,44),12740) entries && (sample.check ((17,45),12862) entries && (sample.check ((17,46),12922) entries && (sample.check ((17,47),12963) entries && (sample.check ((17,48),12940) entries && (sample.check ((17,49),12895) entries && (sample.check ((17,50),12784) entries && (sample.check ((17,51),12648) entries && (sample.check ((17,52),12444) entries && (sample.check ((17,53),12212) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N59
