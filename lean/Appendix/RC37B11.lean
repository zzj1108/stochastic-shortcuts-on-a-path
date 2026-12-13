import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols11_0 : List Nat := columnHints% 37 9 22
private theorem check11_0 : sample.check ((9,22),2590) entries=true := by
  apply check_from_cache sample ((9,22),2590) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 37 9 23
private theorem check11_1 : sample.check ((9,23),2739) entries=true := by
  apply check_from_cache sample ((9,23),2739) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 37 9 24
private theorem check11_2 : sample.check ((9,24),2856) entries=true := by
  apply check_from_cache sample ((9,24),2856) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 37 9 25
private theorem check11_3 : sample.check ((9,25),2969) entries=true := by
  apply check_from_cache sample ((9,25),2969) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 37 9 26
private theorem check11_4 : sample.check ((9,26),3048) entries=true := by
  apply check_from_cache sample ((9,26),3048) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 37 9 27
private theorem check11_5 : sample.check ((9,27),3120) entries=true := by
  apply check_from_cache sample ((9,27),3120) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 37 9 28
private theorem check11_6 : sample.check ((9,28),3156) entries=true := by
  apply check_from_cache sample ((9,28),3156) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 37 9 29
private theorem check11_7 : sample.check ((9,29),3182) entries=true := by
  apply check_from_cache sample ((9,29),3182) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 37 9 30
private theorem check11_8 : sample.check ((9,30),3170) entries=true := by
  apply check_from_cache sample ((9,30),3170) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 37 9 31
private theorem check11_9 : sample.check ((9,31),3145) entries=true := by
  apply check_from_cache sample ((9,31),3145) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 37 9 32
private theorem check11_10 : sample.check ((9,32),3080) entries=true := by
  apply check_from_cache sample ((9,32),3080) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 37 9 33
private theorem check11_11 : sample.check ((9,33),2999) entries=true := by
  apply check_from_cache sample ((9,33),2999) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,22),2590) entries && (sample.check ((9,23),2739) entries && (sample.check ((9,24),2856) entries && (sample.check ((9,25),2969) entries && (sample.check ((9,26),3048) entries && (sample.check ((9,27),3120) entries && (sample.check ((9,28),3156) entries && (sample.check ((9,29),3182) entries && (sample.check ((9,30),3170) entries && (sample.check ((9,31),3145) entries && (sample.check ((9,32),3080) entries && (sample.check ((9,33),2999) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N37
