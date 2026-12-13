import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols0_0 : List Nat := columnHints% 40 0 25
private theorem check0_0 : sample.check ((0,25),2912) entries=true := by
  apply check_from_cache sample ((0,25),2912) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 40 0 26
private theorem check0_1 : sample.check ((0,26),3016) entries=true := by
  apply check_from_cache sample ((0,26),3016) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 40 0 27
private theorem check0_2 : sample.check ((0,27),3094) entries=true := by
  apply check_from_cache sample ((0,27),3094) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 40 0 28
private theorem check0_3 : sample.check ((0,28),3171) entries=true := by
  apply check_from_cache sample ((0,28),3171) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 40 0 29
private theorem check0_4 : sample.check ((0,29),3220) entries=true := by
  apply check_from_cache sample ((0,29),3220) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 40 0 30
private theorem check0_5 : sample.check ((0,30),3265) entries=true := by
  apply check_from_cache sample ((0,30),3265) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 40 0 31
private theorem check0_6 : sample.check ((0,31),3280) entries=true := by
  apply check_from_cache sample ((0,31),3280) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 40 0 32
private theorem check0_7 : sample.check ((0,32),3288) entries=true := by
  apply check_from_cache sample ((0,32),3288) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 40 0 33
private theorem check0_8 : sample.check ((0,33),3264) entries=true := by
  apply check_from_cache sample ((0,33),3264) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 40 0 34
private theorem check0_9 : sample.check ((0,34),3230) entries=true := by
  apply check_from_cache sample ((0,34),3230) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 40 0 35
private theorem check0_10 : sample.check ((0,35),3162) entries=true := by
  apply check_from_cache sample ((0,35),3162) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 40 0 36
private theorem check0_11 : sample.check ((0,36),3081) entries=true := by
  apply check_from_cache sample ((0,36),3081) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,25),2912) entries && (sample.check ((0,26),3016) entries && (sample.check ((0,27),3094) entries && (sample.check ((0,28),3171) entries && (sample.check ((0,29),3220) entries && (sample.check ((0,30),3265) entries && (sample.check ((0,31),3280) entries && (sample.check ((0,32),3288) entries && (sample.check ((0,33),3264) entries && (sample.check ((0,34),3230) entries && (sample.check ((0,35),3162) entries && (sample.check ((0,36),3081) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N40
