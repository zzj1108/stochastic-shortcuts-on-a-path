import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols10_0 : List Nat := columnHints% 35 8 24
private theorem check10_0 : sample.check ((8,24),2556) entries=true := by
  apply check_from_cache sample ((8,24),2556) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 35 8 25
private theorem check10_1 : sample.check ((8,25),2616) entries=true := by
  apply check_from_cache sample ((8,25),2616) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 35 8 26
private theorem check10_2 : sample.check ((8,26),2669) entries=true := by
  apply check_from_cache sample ((8,26),2669) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 35 8 27
private theorem check10_3 : sample.check ((8,27),2688) entries=true := by
  apply check_from_cache sample ((8,27),2688) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 35 8 28
private theorem check10_4 : sample.check ((8,28),2697) entries=true := by
  apply check_from_cache sample ((8,28),2697) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 35 8 29
private theorem check10_5 : sample.check ((8,29),2670) entries=true := by
  apply check_from_cache sample ((8,29),2670) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 35 8 30
private theorem check10_6 : sample.check ((8,30),2630) entries=true := by
  apply check_from_cache sample ((8,30),2630) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 35 8 31
private theorem check10_7 : sample.check ((8,31),2552) entries=true := by
  apply check_from_cache sample ((8,31),2552) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 35 8 32
private theorem check10_8 : sample.check ((8,32),2458) entries=true := by
  apply check_from_cache sample ((8,32),2458) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 35 8 33
private theorem check10_9 : sample.check ((8,33),2324) entries=true := by
  apply check_from_cache sample ((8,33),2324) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 35 8 34
private theorem check10_10 : sample.check ((8,34),2171) entries=true := by
  apply check_from_cache sample ((8,34),2171) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 35 9 21
private theorem check10_11 : sample.check ((9,21),2170) entries=true := by
  apply check_from_cache sample ((9,21),2170) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,24),2556) entries && (sample.check ((8,25),2616) entries && (sample.check ((8,26),2669) entries && (sample.check ((8,27),2688) entries && (sample.check ((8,28),2697) entries && (sample.check ((8,29),2670) entries && (sample.check ((8,30),2630) entries && (sample.check ((8,31),2552) entries && (sample.check ((8,32),2458) entries && (sample.check ((8,33),2324) entries && (sample.check ((8,34),2171) entries && (sample.check ((9,21),2170) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N35
