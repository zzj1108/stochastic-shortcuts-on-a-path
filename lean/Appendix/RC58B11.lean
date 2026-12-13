import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols11_0 : List Nat := columnHints% 58 9 46
private theorem check11_0 : sample.check ((9,46),12684) entries=true := by
  apply check_from_cache sample ((9,46),12684) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 58 9 47
private theorem check11_1 : sample.check ((9,47),12659) entries=true := by
  apply check_from_cache sample ((9,47),12659) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 58 9 48
private theorem check11_2 : sample.check ((9,48),12578) entries=true := by
  apply check_from_cache sample ((9,48),12578) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 58 9 49
private theorem check11_3 : sample.check ((9,49),12478) entries=true := by
  apply check_from_cache sample ((9,49),12478) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 58 9 50
private theorem check11_4 : sample.check ((9,50),12320) entries=true := by
  apply check_from_cache sample ((9,50),12320) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 58 9 51
private theorem check11_5 : sample.check ((9,51),12140) entries=true := by
  apply check_from_cache sample ((9,51),12140) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 58 9 52
private theorem check11_6 : sample.check ((9,52),11900) entries=true := by
  apply check_from_cache sample ((9,52),11900) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 58 9 53
private theorem check11_7 : sample.check ((9,53),11635) entries=true := by
  apply check_from_cache sample ((9,53),11635) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 58 9 54
private theorem check11_8 : sample.check ((9,54),11308) entries=true := by
  apply check_from_cache sample ((9,54),11308) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 58 9 55
private theorem check11_9 : sample.check ((9,55),10953) entries=true := by
  apply check_from_cache sample ((9,55),10953) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 58 10 35
private theorem check11_10 : sample.check ((10,35),11000) entries=true := by
  apply check_from_cache sample ((10,35),11000) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 58 10 36
private theorem check11_11 : sample.check ((10,36),11308) entries=true := by
  apply check_from_cache sample ((10,36),11308) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,46),12684) entries && (sample.check ((9,47),12659) entries && (sample.check ((9,48),12578) entries && (sample.check ((9,49),12478) entries && (sample.check ((9,50),12320) entries && (sample.check ((9,51),12140) entries && (sample.check ((9,52),11900) entries && (sample.check ((9,53),11635) entries && (sample.check ((9,54),11308) entries && (sample.check ((9,55),10953) entries && (sample.check ((10,35),11000) entries && (sample.check ((10,36),11308) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N58
