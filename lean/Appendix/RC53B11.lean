import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols11_0 : List Nat := columnHints% 53 10 34
private theorem check11_0 : sample.check ((10,34),8822) entries=true := by
  apply check_from_cache sample ((10,34),8822) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 53 10 35
private theorem check11_1 : sample.check ((10,35),9020) entries=true := by
  apply check_from_cache sample ((10,35),9020) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 53 10 36
private theorem check11_2 : sample.check ((10,36),9213) entries=true := by
  apply check_from_cache sample ((10,36),9213) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 53 10 37
private theorem check11_3 : sample.check ((10,37),9360) entries=true := by
  apply check_from_cache sample ((10,37),9360) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 53 10 38
private theorem check11_4 : sample.check ((10,38),9499) entries=true := by
  apply check_from_cache sample ((10,38),9499) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 53 10 39
private theorem check11_5 : sample.check ((10,39),9590) entries=true := by
  apply check_from_cache sample ((10,39),9590) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 53 10 40
private theorem check11_6 : sample.check ((10,40),9670) entries=true := by
  apply check_from_cache sample ((10,40),9670) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 53 10 41
private theorem check11_7 : sample.check ((10,41),9700) entries=true := by
  apply check_from_cache sample ((10,41),9700) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 53 10 42
private theorem check11_8 : sample.check ((10,42),9716) entries=true := by
  apply check_from_cache sample ((10,42),9716) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 53 10 43
private theorem check11_9 : sample.check ((10,43),9680) entries=true := by
  apply check_from_cache sample ((10,43),9680) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 53 10 44
private theorem check11_10 : sample.check ((10,44),9627) entries=true := by
  apply check_from_cache sample ((10,44),9627) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 53 10 45
private theorem check11_11 : sample.check ((10,45),9520) entries=true := by
  apply check_from_cache sample ((10,45),9520) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,34),8822) entries && (sample.check ((10,35),9020) entries && (sample.check ((10,36),9213) entries && (sample.check ((10,37),9360) entries && (sample.check ((10,38),9499) entries && (sample.check ((10,39),9590) entries && (sample.check ((10,40),9670) entries && (sample.check ((10,41),9700) entries && (sample.check ((10,42),9716) entries && (sample.check ((10,43),9680) entries && (sample.check ((10,44),9627) entries && (sample.check ((10,45),9520) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N53
