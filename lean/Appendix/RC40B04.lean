import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols4_0 : List Nat := columnHints% 40 3 22
private theorem check4_0 : sample.check ((3,22),3048) entries=true := by
  apply check_from_cache sample ((3,22),3048) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 40 3 23
private theorem check4_1 : sample.check ((3,23),3197) entries=true := by
  apply check_from_cache sample ((3,23),3197) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 40 3 24
private theorem check4_2 : sample.check ((3,24),3320) entries=true := by
  apply check_from_cache sample ((3,24),3320) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 40 3 25
private theorem check4_3 : sample.check ((3,25),3445) entries=true := by
  apply check_from_cache sample ((3,25),3445) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 40 3 26
private theorem check4_4 : sample.check ((3,26),3542) entries=true := by
  apply check_from_cache sample ((3,26),3542) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 40 3 27
private theorem check4_5 : sample.check ((3,27),3638) entries=true := by
  apply check_from_cache sample ((3,27),3638) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 40 3 28
private theorem check4_6 : sample.check ((3,28),3704) entries=true := by
  apply check_from_cache sample ((3,28),3704) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 40 3 29
private theorem check4_7 : sample.check ((3,29),3766) entries=true := by
  apply check_from_cache sample ((3,29),3766) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 40 3 30
private theorem check4_8 : sample.check ((3,30),3796) entries=true := by
  apply check_from_cache sample ((3,30),3796) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 40 3 31
private theorem check4_9 : sample.check ((3,31),3819) entries=true := by
  apply check_from_cache sample ((3,31),3819) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 40 3 32
private theorem check4_10 : sample.check ((3,32),3808) entries=true := by
  apply check_from_cache sample ((3,32),3808) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 40 3 33
private theorem check4_11 : sample.check ((3,33),3787) entries=true := by
  apply check_from_cache sample ((3,33),3787) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,22),3048) entries && (sample.check ((3,23),3197) entries && (sample.check ((3,24),3320) entries && (sample.check ((3,25),3445) entries && (sample.check ((3,26),3542) entries && (sample.check ((3,27),3638) entries && (sample.check ((3,28),3704) entries && (sample.check ((3,29),3766) entries && (sample.check ((3,30),3796) entries && (sample.check ((3,31),3819) entries && (sample.check ((3,32),3808) entries && (sample.check ((3,33),3787) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N40
