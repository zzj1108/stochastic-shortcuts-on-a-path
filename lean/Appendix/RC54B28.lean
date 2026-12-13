import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols28_0 : List Nat := columnHints% 54 18 42
private theorem check28_0 : sample.check ((18,42),9380) entries=true := by
  apply check_from_cache sample ((18,42),9380) cols28_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols28_1 : List Nat := columnHints% 54 18 43
private theorem check28_1 : sample.check ((18,43),9416) entries=true := by
  apply check_from_cache sample ((18,43),9416) cols28_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols28_2 : List Nat := columnHints% 54 18 44
private theorem check28_2 : sample.check ((18,44),9432) entries=true := by
  apply check_from_cache sample ((18,44),9432) cols28_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols28_3 : List Nat := columnHints% 54 18 45
private theorem check28_3 : sample.check ((18,45),9386) entries=true := by
  apply check_from_cache sample ((18,45),9386) cols28_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols28_4 : List Nat := columnHints% 54 18 46
private theorem check28_4 : sample.check ((18,46),9317) entries=true := by
  apply check_from_cache sample ((18,46),9317) cols28_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check28_5 : sample.check ((18,47),9184) entries=true := by decide +kernel
private theorem check28_6 : sample.check ((18,48),9025) entries=true := by decide +kernel
private theorem check28_7 : sample.check ((18,49),8800) entries=true := by decide +kernel
private theorem check28_8 : sample.check ((18,50),8546) entries=true := by decide +kernel
private theorem check28_9 : sample.check ((18,51),8224) entries=true := by decide +kernel
private theorem check28_10 : sample.check ((19,37),8288) entries=true := by decide +kernel
private theorem check28_11 : sample.check ((19,38),8520) entries=true := by decide +kernel
theorem block28 : group28.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,42),9380) entries && (sample.check ((18,43),9416) entries && (sample.check ((18,44),9432) entries && (sample.check ((18,45),9386) entries && (sample.check ((18,46),9317) entries && (sample.check ((18,47),9184) entries && (sample.check ((18,48),9025) entries && (sample.check ((18,49),8800) entries && (sample.check ((18,50),8546) entries && (sample.check ((18,51),8224) entries && (sample.check ((19,37),8288) entries && (sample.check ((19,38),8520) entries && (true)))))))))))))=true
  simp only [check28_0,check28_1,check28_2,check28_3,check28_4,check28_5,check28_6,check28_7,check28_8,check28_9,check28_10,check28_11,Bool.true_and]
end Shortcuts.Appendix.N54
