import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols13_0 : List Nat := columnHints% 54 9 40
private theorem check13_0 : sample.check ((9,40),10150) entries=true := by
  apply check_from_cache sample ((9,40),10150) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 54 9 41
private theorem check13_1 : sample.check ((9,41),10220) entries=true := by
  apply check_from_cache sample ((9,41),10220) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 54 9 42
private theorem check13_2 : sample.check ((9,42),10240) entries=true := by
  apply check_from_cache sample ((9,42),10240) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 54 9 43
private theorem check13_3 : sample.check ((9,43),10246) entries=true := by
  apply check_from_cache sample ((9,43),10246) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 54 9 44
private theorem check13_4 : sample.check ((9,44),10200) entries=true := by
  apply check_from_cache sample ((9,44),10200) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 54 9 45
private theorem check13_5 : sample.check ((9,45),10137) entries=true := by
  apply check_from_cache sample ((9,45),10137) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 54 9 46
private theorem check13_6 : sample.check ((9,46),10020) entries=true := by
  apply check_from_cache sample ((9,46),10020) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 54 9 47
private theorem check13_7 : sample.check ((9,47),9883) entries=true := by
  apply check_from_cache sample ((9,47),9883) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 54 9 48
private theorem check13_8 : sample.check ((9,48),9690) entries=true := by
  apply check_from_cache sample ((9,48),9690) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 54 9 49
private theorem check13_9 : sample.check ((9,49),9474) entries=true := by
  apply check_from_cache sample ((9,49),9474) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 54 9 50
private theorem check13_10 : sample.check ((9,50),9200) entries=true := by
  apply check_from_cache sample ((9,50),9200) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 54 9 51
private theorem check13_11 : sample.check ((9,51),8900) entries=true := by
  apply check_from_cache sample ((9,51),8900) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,40),10150) entries && (sample.check ((9,41),10220) entries && (sample.check ((9,42),10240) entries && (sample.check ((9,43),10246) entries && (sample.check ((9,44),10200) entries && (sample.check ((9,45),10137) entries && (sample.check ((9,46),10020) entries && (sample.check ((9,47),9883) entries && (sample.check ((9,48),9690) entries && (sample.check ((9,49),9474) entries && (sample.check ((9,50),9200) entries && (sample.check ((9,51),8900) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N54
