import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols8_0 : List Nat := columnHints% 41 7 25
private theorem check8_0 : sample.check ((7,25),3852) entries=true := by
  apply check_from_cache sample ((7,25),3852) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 41 7 26
private theorem check8_1 : sample.check ((7,26),3984) entries=true := by
  apply check_from_cache sample ((7,26),3984) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 41 7 27
private theorem check8_2 : sample.check ((7,27),4114) entries=true := by
  apply check_from_cache sample ((7,27),4114) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 41 7 28
private theorem check8_3 : sample.check ((7,28),4210) entries=true := by
  apply check_from_cache sample ((7,28),4210) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 41 7 29
private theorem check8_4 : sample.check ((7,29),4301) entries=true := by
  apply check_from_cache sample ((7,29),4301) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 41 7 30
private theorem check8_5 : sample.check ((7,30),4356) entries=true := by
  apply check_from_cache sample ((7,30),4356) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 41 7 31
private theorem check8_6 : sample.check ((7,31),4403) entries=true := by
  apply check_from_cache sample ((7,31),4403) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 41 7 32
private theorem check8_7 : sample.check ((7,32),4412) entries=true := by
  apply check_from_cache sample ((7,32),4412) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 41 7 33
private theorem check8_8 : sample.check ((7,33),4410) entries=true := by
  apply check_from_cache sample ((7,33),4410) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 41 7 34
private theorem check8_9 : sample.check ((7,34),4368) entries=true := by
  apply check_from_cache sample ((7,34),4368) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 41 7 35
private theorem check8_10 : sample.check ((7,35),4312) entries=true := by
  apply check_from_cache sample ((7,35),4312) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 41 7 36
private theorem check8_11 : sample.check ((7,36),4214) entries=true := by
  apply check_from_cache sample ((7,36),4214) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,25),3852) entries && (sample.check ((7,26),3984) entries && (sample.check ((7,27),4114) entries && (sample.check ((7,28),4210) entries && (sample.check ((7,29),4301) entries && (sample.check ((7,30),4356) entries && (sample.check ((7,31),4403) entries && (sample.check ((7,32),4412) entries && (sample.check ((7,33),4410) entries && (sample.check ((7,34),4368) entries && (sample.check ((7,35),4312) entries && (sample.check ((7,36),4214) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N41
