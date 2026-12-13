import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols3_0 : List Nat := columnHints% 57 5 43
private theorem check3_0 : sample.check ((5,43),11373) entries=true := by
  apply check_from_cache sample ((5,43),11373) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 57 5 44
private theorem check3_1 : sample.check ((5,44),11400) entries=true := by
  apply check_from_cache sample ((5,44),11400) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 57 5 45
private theorem check3_2 : sample.check ((5,45),11415) entries=true := by
  apply check_from_cache sample ((5,45),11415) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 57 5 46
private theorem check3_3 : sample.check ((5,46),11380) entries=true := by
  apply check_from_cache sample ((5,46),11380) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 57 5 47
private theorem check3_4 : sample.check ((5,47),11330) entries=true := by
  apply check_from_cache sample ((5,47),11330) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 57 5 48
private theorem check3_5 : sample.check ((5,48),11228) entries=true := by
  apply check_from_cache sample ((5,48),11228) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 57 5 49
private theorem check3_6 : sample.check ((5,49),11108) entries=true := by
  apply check_from_cache sample ((5,49),11108) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 57 5 50
private theorem check3_7 : sample.check ((5,50),10934) entries=true := by
  apply check_from_cache sample ((5,50),10934) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 57 5 51
private theorem check3_8 : sample.check ((5,51),10739) entries=true := by
  apply check_from_cache sample ((5,51),10739) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 57 5 52
private theorem check3_9 : sample.check ((5,52),10488) entries=true := by
  apply check_from_cache sample ((5,52),10488) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 57 6 36
private theorem check3_10 : sample.check ((6,36),10570) entries=true := by
  apply check_from_cache sample ((6,36),10570) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 57 6 37
private theorem check3_11 : sample.check ((6,37),10780) entries=true := by
  apply check_from_cache sample ((6,37),10780) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,43),11373) entries && (sample.check ((5,44),11400) entries && (sample.check ((5,45),11415) entries && (sample.check ((5,46),11380) entries && (sample.check ((5,47),11330) entries && (sample.check ((5,48),11228) entries && (sample.check ((5,49),11108) entries && (sample.check ((5,50),10934) entries && (sample.check ((5,51),10739) entries && (sample.check ((5,52),10488) entries && (sample.check ((6,36),10570) entries && (sample.check ((6,37),10780) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N57
