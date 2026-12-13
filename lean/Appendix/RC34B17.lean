import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private theorem check17_0 : sample.check ((12,33),1760) entries=true := by decide +kernel
private theorem check17_1 : sample.check ((13,22),1664) entries=true := by decide +kernel
private theorem check17_2 : sample.check ((13,23),1800) entries=true := by decide +kernel
private theorem check17_3 : sample.check ((13,24),1900) entries=true := by decide +kernel
private theorem check17_4 : sample.check ((13,25),1991) entries=true := by decide +kernel
private def cols17_5 : List Nat := columnHints% 34 13 26
private theorem check17_5 : sample.check ((13,26),2044) entries=true := by
  apply check_from_cache sample ((13,26),2044) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 34 13 27
private theorem check17_6 : sample.check ((13,27),2085) entries=true := by
  apply check_from_cache sample ((13,27),2085) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 34 13 28
private theorem check17_7 : sample.check ((13,28),2086) entries=true := by
  apply check_from_cache sample ((13,28),2086) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_8 : sample.check ((13,29),2072) entries=true := by decide +kernel
private theorem check17_9 : sample.check ((13,30),2016) entries=true := by decide +kernel
private theorem check17_10 : sample.check ((13,31),1942) entries=true := by decide +kernel
private theorem check17_11 : sample.check ((13,32),1824) entries=true := by decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,33),1760) entries && (sample.check ((13,22),1664) entries && (sample.check ((13,23),1800) entries && (sample.check ((13,24),1900) entries && (sample.check ((13,25),1991) entries && (sample.check ((13,26),2044) entries && (sample.check ((13,27),2085) entries && (sample.check ((13,28),2086) entries && (sample.check ((13,29),2072) entries && (sample.check ((13,30),2016) entries && (sample.check ((13,31),1942) entries && (sample.check ((13,32),1824) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N34
