import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols17_0 : List Nat := columnHints% 54 11 44
private theorem check17_0 : sample.check ((11,44),10240) entries=true := by
  apply check_from_cache sample ((11,44),10240) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 54 11 45
private theorem check17_1 : sample.check ((11,45),10180) entries=true := by
  apply check_from_cache sample ((11,45),10180) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 54 11 46
private theorem check17_2 : sample.check ((11,46),10064) entries=true := by
  apply check_from_cache sample ((11,46),10064) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 54 11 47
private theorem check17_3 : sample.check ((11,47),9927) entries=true := by
  apply check_from_cache sample ((11,47),9927) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 54 11 48
private theorem check17_4 : sample.check ((11,48),9732) entries=true := by
  apply check_from_cache sample ((11,48),9732) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 54 11 49
private theorem check17_5 : sample.check ((11,49),9513) entries=true := by
  apply check_from_cache sample ((11,49),9513) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 54 11 50
private theorem check17_6 : sample.check ((11,50),9234) entries=true := by
  apply check_from_cache sample ((11,50),9234) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 54 11 51
private theorem check17_7 : sample.check ((11,51),8928) entries=true := by
  apply check_from_cache sample ((11,51),8928) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 54 11 52
private theorem check17_8 : sample.check ((11,52),8560) entries=true := by
  apply check_from_cache sample ((11,52),8560) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 54 12 32
private theorem check17_9 : sample.check ((12,32),8473) entries=true := by
  apply check_from_cache sample ((12,32),8473) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 54 12 33
private theorem check17_10 : sample.check ((12,33),8760) entries=true := by
  apply check_from_cache sample ((12,33),8760) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 54 12 34
private theorem check17_11 : sample.check ((12,34),9045) entries=true := by
  apply check_from_cache sample ((12,34),9045) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,44),10240) entries && (sample.check ((11,45),10180) entries && (sample.check ((11,46),10064) entries && (sample.check ((11,47),9927) entries && (sample.check ((11,48),9732) entries && (sample.check ((11,49),9513) entries && (sample.check ((11,50),9234) entries && (sample.check ((11,51),8928) entries && (sample.check ((11,52),8560) entries && (sample.check ((12,32),8473) entries && (sample.check ((12,33),8760) entries && (sample.check ((12,34),9045) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N54
