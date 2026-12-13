import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols3_0 : List Nat := columnHints% 35 3 19
private theorem check3_0 : sample.check ((3,19),2031) entries=true := by
  apply check_from_cache sample ((3,19),2031) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 35 3 20
private theorem check3_1 : sample.check ((3,20),2136) entries=true := by
  apply check_from_cache sample ((3,20),2136) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 35 3 21
private theorem check3_2 : sample.check ((3,21),2244) entries=true := by
  apply check_from_cache sample ((3,21),2244) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 35 3 22
private theorem check3_3 : sample.check ((3,22),2328) entries=true := by
  apply check_from_cache sample ((3,22),2328) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 35 3 23
private theorem check3_4 : sample.check ((3,23),2412) entries=true := by
  apply check_from_cache sample ((3,23),2412) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 35 3 24
private theorem check3_5 : sample.check ((3,24),2470) entries=true := by
  apply check_from_cache sample ((3,24),2470) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 35 3 25
private theorem check3_6 : sample.check ((3,25),2525) entries=true := by
  apply check_from_cache sample ((3,25),2525) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 35 3 26
private theorem check3_7 : sample.check ((3,26),2552) entries=true := by
  apply check_from_cache sample ((3,26),2552) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 35 3 27
private theorem check3_8 : sample.check ((3,27),2573) entries=true := by
  apply check_from_cache sample ((3,27),2573) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 35 3 28
private theorem check3_9 : sample.check ((3,28),2564) entries=true := by
  apply check_from_cache sample ((3,28),2564) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 35 3 29
private theorem check3_10 : sample.check ((3,29),2546) entries=true := by
  apply check_from_cache sample ((3,29),2546) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 35 3 30
private theorem check3_11 : sample.check ((3,30),2496) entries=true := by
  apply check_from_cache sample ((3,30),2496) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,19),2031) entries && (sample.check ((3,20),2136) entries && (sample.check ((3,21),2244) entries && (sample.check ((3,22),2328) entries && (sample.check ((3,23),2412) entries && (sample.check ((3,24),2470) entries && (sample.check ((3,25),2525) entries && (sample.check ((3,26),2552) entries && (sample.check ((3,27),2573) entries && (sample.check ((3,28),2564) entries && (sample.check ((3,29),2546) entries && (sample.check ((3,30),2496) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N35
