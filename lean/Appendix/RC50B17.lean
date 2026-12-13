import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols17_0 : List Nat := columnHints% 50 11 43
private theorem check17_0 : sample.check ((11,43),7894) entries=true := by
  apply check_from_cache sample ((11,43),7894) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 50 11 44
private theorem check17_1 : sample.check ((11,44),7744) entries=true := by
  apply check_from_cache sample ((11,44),7744) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 50 11 45
private theorem check17_2 : sample.check ((11,45),7572) entries=true := by
  apply check_from_cache sample ((11,45),7572) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 50 11 46
private theorem check17_3 : sample.check ((11,46),7344) entries=true := by
  apply check_from_cache sample ((11,46),7344) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 50 11 47
private theorem check17_4 : sample.check ((11,47),7091) entries=true := by
  apply check_from_cache sample ((11,47),7091) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 50 11 48
private theorem check17_5 : sample.check ((11,48),6780) entries=true := by
  apply check_from_cache sample ((11,48),6780) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_6 : sample.check ((11,49),6441) entries=true := by decide +kernel
private def cols17_7 : List Nat := columnHints% 50 12 30
private theorem check17_7 : sample.check ((12,30),6672) entries=true := by
  apply check_from_cache sample ((12,30),6672) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 50 12 31
private theorem check17_8 : sample.check ((12,31),6918) entries=true := by
  apply check_from_cache sample ((12,31),6918) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 50 12 32
private theorem check17_9 : sample.check ((12,32),7161) entries=true := by
  apply check_from_cache sample ((12,32),7161) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 50 12 33
private theorem check17_10 : sample.check ((12,33),7360) entries=true := by
  apply check_from_cache sample ((12,33),7360) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 50 12 34
private theorem check17_11 : sample.check ((12,34),7553) entries=true := by
  apply check_from_cache sample ((12,34),7553) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,43),7894) entries && (sample.check ((11,44),7744) entries && (sample.check ((11,45),7572) entries && (sample.check ((11,46),7344) entries && (sample.check ((11,47),7091) entries && (sample.check ((11,48),6780) entries && (sample.check ((11,49),6441) entries && (sample.check ((12,30),6672) entries && (sample.check ((12,31),6918) entries && (sample.check ((12,32),7161) entries && (sample.check ((12,33),7360) entries && (sample.check ((12,34),7553) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N50
