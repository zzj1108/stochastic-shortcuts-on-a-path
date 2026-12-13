import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols11_0 : List Nat := columnHints% 40 7 30
private theorem check11_0 : sample.check ((7,30),4070) entries=true := by
  apply check_from_cache sample ((7,30),4070) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 40 7 31
private theorem check11_1 : sample.check ((7,31),4098) entries=true := by
  apply check_from_cache sample ((7,31),4098) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 40 7 32
private theorem check11_2 : sample.check ((7,32),4088) entries=true := by
  apply check_from_cache sample ((7,32),4088) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 40 7 33
private theorem check11_3 : sample.check ((7,33),4066) entries=true := by
  apply check_from_cache sample ((7,33),4066) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 40 7 34
private theorem check11_4 : sample.check ((7,34),4004) entries=true := by
  apply check_from_cache sample ((7,34),4004) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 40 7 35
private theorem check11_5 : sample.check ((7,35),3927) entries=true := by
  apply check_from_cache sample ((7,35),3927) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 40 7 36
private theorem check11_6 : sample.check ((7,36),3808) entries=true := by
  apply check_from_cache sample ((7,36),3808) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 40 7 37
private theorem check11_7 : sample.check ((7,37),3671) entries=true := by
  apply check_from_cache sample ((7,37),3671) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 40 7 38
private theorem check11_8 : sample.check ((7,38),3490) entries=true := by
  apply check_from_cache sample ((7,38),3490) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 40 7 39
private theorem check11_9 : sample.check ((7,39),3288) entries=true := by
  apply check_from_cache sample ((7,39),3288) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 40 8 21
private theorem check11_10 : sample.check ((8,21),2932) entries=true := by
  apply check_from_cache sample ((8,21),2932) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 40 8 22
private theorem check11_11 : sample.check ((8,22),3133) entries=true := by
  apply check_from_cache sample ((8,22),3133) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,30),4070) entries && (sample.check ((7,31),4098) entries && (sample.check ((7,32),4088) entries && (sample.check ((7,33),4066) entries && (sample.check ((7,34),4004) entries && (sample.check ((7,35),3927) entries && (sample.check ((7,36),3808) entries && (sample.check ((7,37),3671) entries && (sample.check ((7,38),3490) entries && (sample.check ((7,39),3288) entries && (sample.check ((8,21),2932) entries && (sample.check ((8,22),3133) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N40
