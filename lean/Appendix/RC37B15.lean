import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols15_0 : List Nat := columnHints% 37 12 29
private theorem check15_0 : sample.check ((12,29),2952) entries=true := by
  apply check_from_cache sample ((12,29),2952) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 37 12 30
private theorem check15_1 : sample.check ((12,30),2967) entries=true := by
  apply check_from_cache sample ((12,30),2967) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 37 12 31
private theorem check15_2 : sample.check ((12,31),2940) entries=true := by
  apply check_from_cache sample ((12,31),2940) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 37 12 32
private theorem check15_3 : sample.check ((12,32),2897) entries=true := by
  apply check_from_cache sample ((12,32),2897) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_4 : sample.check ((12,33),2810) entries=true := by decide +kernel
private theorem check15_5 : sample.check ((12,34),2704) entries=true := by decide +kernel
private theorem check15_6 : sample.check ((12,35),2552) entries=true := by decide +kernel
private theorem check15_7 : sample.check ((13,25),2528) entries=true := by decide +kernel
private theorem check15_8 : sample.check ((13,26),2638) entries=true := by decide +kernel
private theorem check15_9 : sample.check ((13,27),2739) entries=true := by decide +kernel
private theorem check15_10 : sample.check ((13,28),2800) entries=true := by decide +kernel
private def cols15_11 : List Nat := columnHints% 37 13 29
private theorem check15_11 : sample.check ((13,29),2849) entries=true := by
  apply check_from_cache sample ((13,29),2849) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,29),2952) entries && (sample.check ((12,30),2967) entries && (sample.check ((12,31),2940) entries && (sample.check ((12,32),2897) entries && (sample.check ((12,33),2810) entries && (sample.check ((12,34),2704) entries && (sample.check ((12,35),2552) entries && (sample.check ((13,25),2528) entries && (sample.check ((13,26),2638) entries && (sample.check ((13,27),2739) entries && (sample.check ((13,28),2800) entries && (sample.check ((13,29),2849) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N37
