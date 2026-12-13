import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols11_0 : List Nat := columnHints% 36 9 32
private theorem check11_0 : sample.check ((9,32),2750) entries=true := by
  apply check_from_cache sample ((9,32),2750) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 36 9 33
private theorem check11_1 : sample.check ((9,33),2648) entries=true := by
  apply check_from_cache sample ((9,33),2648) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 36 9 34
private theorem check11_2 : sample.check ((9,34),2504) entries=true := by
  apply check_from_cache sample ((9,34),2504) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_3 : sample.check ((9,35),2340) entries=true := by decide +kernel
private theorem check11_4 : sample.check ((10,22),2349) entries=true := by decide +kernel
private def cols11_5 : List Nat := columnHints% 36 10 23
private theorem check11_5 : sample.check ((10,23),2476) entries=true := by
  apply check_from_cache sample ((10,23),2476) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 36 10 24
private theorem check11_6 : sample.check ((10,24),2599) entries=true := by
  apply check_from_cache sample ((10,24),2599) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 36 10 25
private theorem check11_7 : sample.check ((10,25),2688) entries=true := by
  apply check_from_cache sample ((10,25),2688) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 36 10 26
private theorem check11_8 : sample.check ((10,26),2770) entries=true := by
  apply check_from_cache sample ((10,26),2770) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 36 10 27
private theorem check11_9 : sample.check ((10,27),2816) entries=true := by
  apply check_from_cache sample ((10,27),2816) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 36 10 28
private theorem check11_10 : sample.check ((10,28),2852) entries=true := by
  apply check_from_cache sample ((10,28),2852) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 36 10 29
private theorem check11_11 : sample.check ((10,29),2850) entries=true := by
  apply check_from_cache sample ((10,29),2850) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,32),2750) entries && (sample.check ((9,33),2648) entries && (sample.check ((9,34),2504) entries && (sample.check ((9,35),2340) entries && (sample.check ((10,22),2349) entries && (sample.check ((10,23),2476) entries && (sample.check ((10,24),2599) entries && (sample.check ((10,25),2688) entries && (sample.check ((10,26),2770) entries && (sample.check ((10,27),2816) entries && (sample.check ((10,28),2852) entries && (sample.check ((10,29),2850) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N36
