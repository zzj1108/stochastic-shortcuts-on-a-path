import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private theorem check21_0 : sample.check ((17,38),10410) entries=true := by decide +kernel
private theorem check21_1 : sample.check ((17,39),10689) entries=true := by decide +kernel
private theorem check21_2 : sample.check ((17,40),10912) entries=true := by decide +kernel
private def cols21_3 : List Nat := columnHints% 57 17 41
private theorem check21_3 : sample.check ((17,41),11123) entries=true := by
  apply check_from_cache sample ((17,41),11123) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 57 17 42
private theorem check21_4 : sample.check ((17,42),11276) entries=true := by
  apply check_from_cache sample ((17,42),11276) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 57 17 43
private theorem check21_5 : sample.check ((17,43),11414) entries=true := by
  apply check_from_cache sample ((17,43),11414) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 57 17 44
private theorem check21_6 : sample.check ((17,44),11492) entries=true := by
  apply check_from_cache sample ((17,44),11492) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 57 17 45
private theorem check21_7 : sample.check ((17,45),11552) entries=true := by
  apply check_from_cache sample ((17,45),11552) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_8 : List Nat := columnHints% 57 17 46
private theorem check21_8 : sample.check ((17,46),11550) entries=true := by
  apply check_from_cache sample ((17,46),11550) cols21_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_9 : List Nat := columnHints% 57 17 47
private theorem check21_9 : sample.check ((17,47),11527) entries=true := by
  apply check_from_cache sample ((17,47),11527) cols21_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_10 : List Nat := columnHints% 57 17 48
private theorem check21_10 : sample.check ((17,48),11440) entries=true := by
  apply check_from_cache sample ((17,48),11440) cols21_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_11 : List Nat := columnHints% 57 17 49
private theorem check21_11 : sample.check ((17,49),11329) entries=true := by
  apply check_from_cache sample ((17,49),11329) cols21_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,38),10410) entries && (sample.check ((17,39),10689) entries && (sample.check ((17,40),10912) entries && (sample.check ((17,41),11123) entries && (sample.check ((17,42),11276) entries && (sample.check ((17,43),11414) entries && (sample.check ((17,44),11492) entries && (sample.check ((17,45),11552) entries && (sample.check ((17,46),11550) entries && (sample.check ((17,47),11527) entries && (sample.check ((17,48),11440) entries && (sample.check ((17,49),11329) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N57
