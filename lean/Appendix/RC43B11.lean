import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols11_0 : List Nat := columnHints% 43 9 29
private theorem check11_0 : sample.check ((9,29),4808) entries=true := by
  apply check_from_cache sample ((9,29),4808) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 43 9 30
private theorem check11_1 : sample.check ((9,30),4910) entries=true := by
  apply check_from_cache sample ((9,30),4910) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 43 9 31
private theorem check11_2 : sample.check ((9,31),5005) entries=true := by
  apply check_from_cache sample ((9,31),5005) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 43 9 32
private theorem check11_3 : sample.check ((9,32),5060) entries=true := by
  apply check_from_cache sample ((9,32),5060) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 43 9 33
private theorem check11_4 : sample.check ((9,33),5105) entries=true := by
  apply check_from_cache sample ((9,33),5105) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 43 9 34
private theorem check11_5 : sample.check ((9,34),5108) entries=true := by
  apply check_from_cache sample ((9,34),5108) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 43 9 35
private theorem check11_6 : sample.check ((9,35),5098) entries=true := by
  apply check_from_cache sample ((9,35),5098) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 43 9 36
private theorem check11_7 : sample.check ((9,36),5044) entries=true := by
  apply check_from_cache sample ((9,36),5044) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 43 9 37
private theorem check11_8 : sample.check ((9,37),4974) entries=true := by
  apply check_from_cache sample ((9,37),4974) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 43 9 38
private theorem check11_9 : sample.check ((9,38),4858) entries=true := by
  apply check_from_cache sample ((9,38),4858) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 43 9 39
private theorem check11_10 : sample.check ((9,39),4723) entries=true := by
  apply check_from_cache sample ((9,39),4723) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 43 9 40
private theorem check11_11 : sample.check ((9,40),4540) entries=true := by
  apply check_from_cache sample ((9,40),4540) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,29),4808) entries && (sample.check ((9,30),4910) entries && (sample.check ((9,31),5005) entries && (sample.check ((9,32),5060) entries && (sample.check ((9,33),5105) entries && (sample.check ((9,34),5108) entries && (sample.check ((9,35),5098) entries && (sample.check ((9,36),5044) entries && (sample.check ((9,37),4974) entries && (sample.check ((9,38),4858) entries && (sample.check ((9,39),4723) entries && (sample.check ((9,40),4540) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N43
