import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols11_0 : List Nat := columnHints% 49 9 43
private theorem check11_0 : sample.check ((9,43),7316) entries=true := by
  apply check_from_cache sample ((9,43),7316) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 49 9 44
private theorem check11_1 : sample.check ((9,44),7140) entries=true := by
  apply check_from_cache sample ((9,44),7140) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 49 9 45
private theorem check11_2 : sample.check ((9,45),6942) entries=true := by
  apply check_from_cache sample ((9,45),6942) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 49 9 46
private theorem check11_3 : sample.check ((9,46),6690) entries=true := by
  apply check_from_cache sample ((9,46),6690) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 49 9 47
private theorem check11_4 : sample.check ((9,47),6413) entries=true := by
  apply check_from_cache sample ((9,47),6413) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 49 10 29
private theorem check11_5 : sample.check ((10,29),6360) entries=true := by
  apply check_from_cache sample ((10,29),6360) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 49 10 30
private theorem check11_6 : sample.check ((10,30),6605) entries=true := by
  apply check_from_cache sample ((10,30),6605) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 49 10 31
private theorem check11_7 : sample.check ((10,31),6810) entries=true := by
  apply check_from_cache sample ((10,31),6810) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 49 10 32
private theorem check11_8 : sample.check ((10,32),7012) entries=true := by
  apply check_from_cache sample ((10,32),7012) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 49 10 33
private theorem check11_9 : sample.check ((10,33),7172) entries=true := by
  apply check_from_cache sample ((10,33),7172) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 49 10 34
private theorem check11_10 : sample.check ((10,34),7326) entries=true := by
  apply check_from_cache sample ((10,34),7326) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 49 10 35
private theorem check11_11 : sample.check ((10,35),7436) entries=true := by
  apply check_from_cache sample ((10,35),7436) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,43),7316) entries && (sample.check ((9,44),7140) entries && (sample.check ((9,45),6942) entries && (sample.check ((9,46),6690) entries && (sample.check ((9,47),6413) entries && (sample.check ((10,29),6360) entries && (sample.check ((10,30),6605) entries && (sample.check ((10,31),6810) entries && (sample.check ((10,32),7012) entries && (sample.check ((10,33),7172) entries && (sample.check ((10,34),7326) entries && (sample.check ((10,35),7436) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N49
