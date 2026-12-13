import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols13_0 : List Nat := columnHints% 37 10 31
private theorem check13_0 : sample.check ((10,31),3090) entries=true := by
  apply check_from_cache sample ((10,31),3090) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 37 10 32
private theorem check13_1 : sample.check ((10,32),3040) entries=true := by
  apply check_from_cache sample ((10,32),3040) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 37 10 33
private theorem check13_2 : sample.check ((10,33),2948) entries=true := by
  apply check_from_cache sample ((10,33),2948) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 37 10 34
private theorem check13_3 : sample.check ((10,34),2838) entries=true := by
  apply check_from_cache sample ((10,34),2838) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 37 10 35
private theorem check13_4 : sample.check ((10,35),2684) entries=true := by
  apply check_from_cache sample ((10,35),2684) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_5 : sample.check ((10,36),2509) entries=true := by decide +kernel
private theorem check13_6 : sample.check ((11,23),2528) entries=true := by decide +kernel
private def cols13_7 : List Nat := columnHints% 37 11 24
private theorem check13_7 : sample.check ((11,24),2662) entries=true := by
  apply check_from_cache sample ((11,24),2662) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 37 11 25
private theorem check13_8 : sample.check ((11,25),2791) entries=true := by
  apply check_from_cache sample ((11,25),2791) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 37 11 26
private theorem check13_9 : sample.check ((11,26),2884) entries=true := by
  apply check_from_cache sample ((11,26),2884) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 37 11 27
private theorem check13_10 : sample.check ((11,27),2969) entries=true := by
  apply check_from_cache sample ((11,27),2969) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 37 11 28
private theorem check13_11 : sample.check ((11,28),3016) entries=true := by
  apply check_from_cache sample ((11,28),3016) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,31),3090) entries && (sample.check ((10,32),3040) entries && (sample.check ((10,33),2948) entries && (sample.check ((10,34),2838) entries && (sample.check ((10,35),2684) entries && (sample.check ((10,36),2509) entries && (sample.check ((11,23),2528) entries && (sample.check ((11,24),2662) entries && (sample.check ((11,25),2791) entries && (sample.check ((11,26),2884) entries && (sample.check ((11,27),2969) entries && (sample.check ((11,28),3016) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N37
