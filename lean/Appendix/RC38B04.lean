import Appendix.RC38Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N38
open Cert
private theorem check4_0 : sample.check ((9,33),3350) entries=true := by decide +kernel
private theorem check4_1 : sample.check ((10,27),3280) entries=true := by decide +kernel
private def cols4_2 : List Nat := columnHints% 38 10 28
private theorem check4_2 : sample.check ((10,28),3354) entries=true := by
  apply check_from_cache sample ((10,28),3354) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 38 10 29
private theorem check4_3 : sample.check ((10,29),3390) entries=true := by
  apply check_from_cache sample ((10,29),3390) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 38 10 30
private theorem check4_4 : sample.check ((10,30),3415) entries=true := by
  apply check_from_cache sample ((10,30),3415) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 38 10 31
private theorem check4_5 : sample.check ((10,31),3400) entries=true := by
  apply check_from_cache sample ((10,31),3400) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_6 : sample.check ((10,32),3371) entries=true := by decide +kernel
private theorem check4_7 : sample.check ((10,33),3300) entries=true := by decide +kernel
private theorem check4_8 : sample.check ((11,29),3320) entries=true := by decide +kernel
private theorem check4_9 : sample.check ((11,30),3336) entries=true := by decide +kernel
private theorem check4_10 : sample.check ((11,31),3339) entries=true := by decide +kernel
private theorem check4_11 : sample.check ((11,32),3300) entries=true := by decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,33),3350) entries && (sample.check ((10,27),3280) entries && (sample.check ((10,28),3354) entries && (sample.check ((10,29),3390) entries && (sample.check ((10,30),3415) entries && (sample.check ((10,31),3400) entries && (sample.check ((10,32),3371) entries && (sample.check ((10,33),3300) entries && (sample.check ((11,29),3320) entries && (sample.check ((11,30),3336) entries && (sample.check ((11,31),3339) entries && (sample.check ((11,32),3300) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N38
