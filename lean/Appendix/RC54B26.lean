import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private theorem check26_0 : sample.check ((16,51),8534) entries=true := by decide +kernel
private theorem check26_1 : sample.check ((17,35),8322) entries=true := by decide +kernel
private theorem check26_2 : sample.check ((17,36),8592) entries=true := by decide +kernel
private def cols26_3 : List Nat := columnHints% 54 17 37
private theorem check26_3 : sample.check ((17,37),8853) entries=true := by
  apply check_from_cache sample ((17,37),8853) cols26_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_4 : List Nat := columnHints% 54 17 38
private theorem check26_4 : sample.check ((17,38),9060) entries=true := by
  apply check_from_cache sample ((17,38),9060) cols26_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_5 : List Nat := columnHints% 54 17 39
private theorem check26_5 : sample.check ((17,39),9255) entries=true := by
  apply check_from_cache sample ((17,39),9255) cols26_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_6 : List Nat := columnHints% 54 17 40
private theorem check26_6 : sample.check ((17,40),9394) entries=true := by
  apply check_from_cache sample ((17,40),9394) cols26_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_7 : List Nat := columnHints% 54 17 41
private theorem check26_7 : sample.check ((17,41),9518) entries=true := by
  apply check_from_cache sample ((17,41),9518) cols26_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_8 : List Nat := columnHints% 54 17 42
private theorem check26_8 : sample.check ((17,42),9584) entries=true := by
  apply check_from_cache sample ((17,42),9584) cols26_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_9 : List Nat := columnHints% 54 17 43
private theorem check26_9 : sample.check ((17,43),9632) entries=true := by
  apply check_from_cache sample ((17,43),9632) cols26_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_10 : List Nat := columnHints% 54 17 44
private theorem check26_10 : sample.check ((17,44),9620) entries=true := by
  apply check_from_cache sample ((17,44),9620) cols26_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols26_11 : List Nat := columnHints% 54 17 45
private theorem check26_11 : sample.check ((17,45),9587) entries=true := by
  apply check_from_cache sample ((17,45),9587) cols26_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block26 : group26.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,51),8534) entries && (sample.check ((17,35),8322) entries && (sample.check ((17,36),8592) entries && (sample.check ((17,37),8853) entries && (sample.check ((17,38),9060) entries && (sample.check ((17,39),9255) entries && (sample.check ((17,40),9394) entries && (sample.check ((17,41),9518) entries && (sample.check ((17,42),9584) entries && (sample.check ((17,43),9632) entries && (sample.check ((17,44),9620) entries && (sample.check ((17,45),9587) entries && (true)))))))))))))=true
  simp only [check26_0,check26_1,check26_2,check26_3,check26_4,check26_5,check26_6,check26_7,check26_8,check26_9,check26_10,check26_11,Bool.true_and]
end Shortcuts.Appendix.N54
