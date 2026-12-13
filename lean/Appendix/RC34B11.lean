import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols11_0 : List Nat := columnHints% 34 8 18
private theorem check11_0 : sample.check ((8,18),1710) entries=true := by
  apply check_from_cache sample ((8,18),1710) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 34 8 19
private theorem check11_1 : sample.check ((8,19),1850) entries=true := by
  apply check_from_cache sample ((8,19),1850) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 34 8 20
private theorem check11_2 : sample.check ((8,20),1991) entries=true := by
  apply check_from_cache sample ((8,20),1991) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 34 8 21
private theorem check11_3 : sample.check ((8,21),2104) entries=true := by
  apply check_from_cache sample ((8,21),2104) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 34 8 22
private theorem check11_4 : sample.check ((8,22),2215) entries=true := by
  apply check_from_cache sample ((8,22),2215) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 34 8 23
private theorem check11_5 : sample.check ((8,23),2296) entries=true := by
  apply check_from_cache sample ((8,23),2296) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 34 8 24
private theorem check11_6 : sample.check ((8,24),2372) entries=true := by
  apply check_from_cache sample ((8,24),2372) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 34 8 25
private theorem check11_7 : sample.check ((8,25),2416) entries=true := by
  apply check_from_cache sample ((8,25),2416) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 34 8 26
private theorem check11_8 : sample.check ((8,26),2452) entries=true := by
  apply check_from_cache sample ((8,26),2452) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 34 8 27
private theorem check11_9 : sample.check ((8,27),2454) entries=true := by
  apply check_from_cache sample ((8,27),2454) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 34 8 28
private theorem check11_10 : sample.check ((8,28),2445) entries=true := by
  apply check_from_cache sample ((8,28),2445) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 34 8 29
private theorem check11_11 : sample.check ((8,29),2400) entries=true := by
  apply check_from_cache sample ((8,29),2400) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,18),1710) entries && (sample.check ((8,19),1850) entries && (sample.check ((8,20),1991) entries && (sample.check ((8,21),2104) entries && (sample.check ((8,22),2215) entries && (sample.check ((8,23),2296) entries && (sample.check ((8,24),2372) entries && (sample.check ((8,25),2416) entries && (sample.check ((8,26),2452) entries && (sample.check ((8,27),2454) entries && (sample.check ((8,28),2445) entries && (sample.check ((8,29),2400) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N34
