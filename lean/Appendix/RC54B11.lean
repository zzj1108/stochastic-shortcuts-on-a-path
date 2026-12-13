import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols11_0 : List Nat := columnHints% 54 8 38
private theorem check11_0 : sample.check ((8,38),9895) entries=true := by
  apply check_from_cache sample ((8,38),9895) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 54 8 39
private theorem check11_1 : sample.check ((8,39),10000) entries=true := by
  apply check_from_cache sample ((8,39),10000) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 54 8 40
private theorem check11_2 : sample.check ((8,40),10096) entries=true := by
  apply check_from_cache sample ((8,40),10096) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 54 8 41
private theorem check11_3 : sample.check ((8,41),10144) entries=true := by
  apply check_from_cache sample ((8,41),10144) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 54 8 42
private theorem check11_4 : sample.check ((8,42),10180) entries=true := by
  apply check_from_cache sample ((8,42),10180) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 54 8 43
private theorem check11_5 : sample.check ((8,43),10166) entries=true := by
  apply check_from_cache sample ((8,43),10166) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 54 8 44
private theorem check11_6 : sample.check ((8,44),10137) entries=true := by
  apply check_from_cache sample ((8,44),10137) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 54 8 45
private theorem check11_7 : sample.check ((8,45),10056) entries=true := by
  apply check_from_cache sample ((8,45),10056) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 54 8 46
private theorem check11_8 : sample.check ((8,46),9957) entries=true := by
  apply check_from_cache sample ((8,46),9957) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 54 8 47
private theorem check11_9 : sample.check ((8,47),9804) entries=true := by
  apply check_from_cache sample ((8,47),9804) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 54 8 48
private theorem check11_10 : sample.check ((8,48),9630) entries=true := by
  apply check_from_cache sample ((8,48),9630) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 54 8 49
private theorem check11_11 : sample.check ((8,49),9400) entries=true := by
  apply check_from_cache sample ((8,49),9400) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,38),9895) entries && (sample.check ((8,39),10000) entries && (sample.check ((8,40),10096) entries && (sample.check ((8,41),10144) entries && (sample.check ((8,42),10180) entries && (sample.check ((8,43),10166) entries && (sample.check ((8,44),10137) entries && (sample.check ((8,45),10056) entries && (sample.check ((8,46),9957) entries && (sample.check ((8,47),9804) entries && (sample.check ((8,48),9630) entries && (sample.check ((8,49),9400) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N54
