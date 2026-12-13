import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols15_0 : List Nat := columnHints% 40 10 23
private theorem check15_0 : sample.check ((10,23),3124) entries=true := by
  apply check_from_cache sample ((10,23),3124) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 40 10 24
private theorem check15_1 : sample.check ((10,24),3315) entries=true := by
  apply check_from_cache sample ((10,24),3315) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 40 10 25
private theorem check15_2 : sample.check ((10,25),3472) entries=true := by
  apply check_from_cache sample ((10,25),3472) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 40 10 26
private theorem check15_3 : sample.check ((10,26),3626) entries=true := by
  apply check_from_cache sample ((10,26),3626) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 40 10 27
private theorem check15_4 : sample.check ((10,27),3744) entries=true := by
  apply check_from_cache sample ((10,27),3744) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 40 10 28
private theorem check15_5 : sample.check ((10,28),3856) entries=true := by
  apply check_from_cache sample ((10,28),3856) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 40 10 29
private theorem check15_6 : sample.check ((10,29),3930) entries=true := by
  apply check_from_cache sample ((10,29),3930) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 40 10 30
private theorem check15_7 : sample.check ((10,30),3995) entries=true := by
  apply check_from_cache sample ((10,30),3995) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 40 10 31
private theorem check15_8 : sample.check ((10,31),4020) entries=true := by
  apply check_from_cache sample ((10,31),4020) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 40 10 32
private theorem check15_9 : sample.check ((10,32),4033) entries=true := by
  apply check_from_cache sample ((10,32),4033) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 40 10 33
private theorem check15_10 : sample.check ((10,33),4004) entries=true := by
  apply check_from_cache sample ((10,33),4004) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 40 10 34
private theorem check15_11 : sample.check ((10,34),3960) entries=true := by
  apply check_from_cache sample ((10,34),3960) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,23),3124) entries && (sample.check ((10,24),3315) entries && (sample.check ((10,25),3472) entries && (sample.check ((10,26),3626) entries && (sample.check ((10,27),3744) entries && (sample.check ((10,28),3856) entries && (sample.check ((10,29),3930) entries && (sample.check ((10,30),3995) entries && (sample.check ((10,31),4020) entries && (sample.check ((10,32),4033) entries && (sample.check ((10,33),4004) entries && (sample.check ((10,34),3960) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N40
