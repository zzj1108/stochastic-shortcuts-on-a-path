import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols13_0 : List Nat := columnHints% 35 10 32
private theorem check13_0 : sample.check ((10,32),2378) entries=true := by
  apply check_from_cache sample ((10,32),2378) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 35 10 33
private theorem check13_1 : sample.check ((10,33),2244) entries=true := by
  apply check_from_cache sample ((10,33),2244) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_2 : sample.check ((10,34),2090) entries=true := by decide +kernel
private theorem check13_3 : sample.check ((11,22),2080) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((11,23),2214) entries=true := by decide +kernel
private def cols13_5 : List Nat := columnHints% 35 11 24
private theorem check13_5 : sample.check ((11,24),2314) entries=true := by
  apply check_from_cache sample ((11,24),2314) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 35 11 25
private theorem check13_6 : sample.check ((11,25),2407) entries=true := by
  apply check_from_cache sample ((11,25),2407) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 35 11 26
private theorem check13_7 : sample.check ((11,26),2464) entries=true := by
  apply check_from_cache sample ((11,26),2464) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 35 11 27
private theorem check13_8 : sample.check ((11,27),2511) entries=true := by
  apply check_from_cache sample ((11,27),2511) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 35 11 28
private theorem check13_9 : sample.check ((11,28),2520) entries=true := by
  apply check_from_cache sample ((11,28),2520) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 35 11 29
private theorem check13_10 : sample.check ((11,29),2516) entries=true := by
  apply check_from_cache sample ((11,29),2516) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 35 11 30
private theorem check13_11 : sample.check ((11,30),2472) entries=true := by
  apply check_from_cache sample ((11,30),2472) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,32),2378) entries && (sample.check ((10,33),2244) entries && (sample.check ((10,34),2090) entries && (sample.check ((11,22),2080) entries && (sample.check ((11,23),2214) entries && (sample.check ((11,24),2314) entries && (sample.check ((11,25),2407) entries && (sample.check ((11,26),2464) entries && (sample.check ((11,27),2511) entries && (sample.check ((11,28),2520) entries && (sample.check ((11,29),2516) entries && (sample.check ((11,30),2472) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N35
