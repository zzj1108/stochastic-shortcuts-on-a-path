import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols17_0 : List Nat := columnHints% 58 12 55
private theorem check17_0 : sample.check ((12,55),11018) entries=true := by
  apply check_from_cache sample ((12,55),11018) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_1 : sample.check ((13,35),10747) entries=true := by decide +kernel
private def cols17_2 : List Nat := columnHints% 58 13 36
private theorem check17_2 : sample.check ((13,36),11066) entries=true := by
  apply check_from_cache sample ((13,36),11066) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 58 13 37
private theorem check17_3 : sample.check ((13,37),11382) entries=true := by
  apply check_from_cache sample ((13,37),11382) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 58 13 38
private theorem check17_4 : sample.check ((13,38),11648) entries=true := by
  apply check_from_cache sample ((13,38),11648) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 58 13 39
private theorem check17_5 : sample.check ((13,39),11908) entries=true := by
  apply check_from_cache sample ((13,39),11908) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 58 13 40
private theorem check17_6 : sample.check ((13,40),12116) entries=true := by
  apply check_from_cache sample ((13,40),12116) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 58 13 41
private theorem check17_7 : sample.check ((13,41),12315) entries=true := by
  apply check_from_cache sample ((13,41),12315) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 58 13 42
private theorem check17_8 : sample.check ((13,42),12460) entries=true := by
  apply check_from_cache sample ((13,42),12460) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 58 13 43
private theorem check17_9 : sample.check ((13,43),12593) entries=true := by
  apply check_from_cache sample ((13,43),12593) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 58 13 44
private theorem check17_10 : sample.check ((13,44),12670) entries=true := by
  apply check_from_cache sample ((13,44),12670) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 58 13 45
private theorem check17_11 : sample.check ((13,45),12732) entries=true := by
  apply check_from_cache sample ((13,45),12732) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,55),11018) entries && (sample.check ((13,35),10747) entries && (sample.check ((13,36),11066) entries && (sample.check ((13,37),11382) entries && (sample.check ((13,38),11648) entries && (sample.check ((13,39),11908) entries && (sample.check ((13,40),12116) entries && (sample.check ((13,41),12315) entries && (sample.check ((13,42),12460) entries && (sample.check ((13,43),12593) entries && (sample.check ((13,44),12670) entries && (sample.check ((13,45),12732) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N58
