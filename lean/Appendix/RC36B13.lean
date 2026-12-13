import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols13_0 : List Nat := columnHints% 36 11 30
private theorem check13_0 : sample.check ((11,30),2760) entries=true := by
  apply check_from_cache sample ((11,30),2760) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 36 11 31
private theorem check13_1 : sample.check ((11,31),2721) entries=true := by
  apply check_from_cache sample ((11,31),2721) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 36 11 32
private theorem check13_2 : sample.check ((11,32),2640) entries=true := by
  apply check_from_cache sample ((11,32),2640) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_3 : sample.check ((11,33),2541) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((11,34),2398) entries=true := by decide +kernel
private theorem check13_5 : sample.check ((12,24),2371) entries=true := by decide +kernel
private theorem check13_6 : sample.check ((12,25),2476) entries=true := by decide +kernel
private theorem check13_7 : sample.check ((12,26),2573) entries=true := by decide +kernel
private def cols13_8 : List Nat := columnHints% 36 12 27
private theorem check13_8 : sample.check ((12,27),2632) entries=true := by
  apply check_from_cache sample ((12,27),2632) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 36 12 28
private theorem check13_9 : sample.check ((12,28),2680) entries=true := by
  apply check_from_cache sample ((12,28),2680) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 36 12 29
private theorem check13_10 : sample.check ((12,29),2688) entries=true := by
  apply check_from_cache sample ((12,29),2688) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 36 12 30
private theorem check13_11 : sample.check ((12,30),2682) entries=true := by
  apply check_from_cache sample ((12,30),2682) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,30),2760) entries && (sample.check ((11,31),2721) entries && (sample.check ((11,32),2640) entries && (sample.check ((11,33),2541) entries && (sample.check ((11,34),2398) entries && (sample.check ((12,24),2371) entries && (sample.check ((12,25),2476) entries && (sample.check ((12,26),2573) entries && (sample.check ((12,27),2632) entries && (sample.check ((12,28),2680) entries && (sample.check ((12,29),2688) entries && (sample.check ((12,30),2682) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N36
