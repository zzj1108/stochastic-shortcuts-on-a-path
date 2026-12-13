import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private def cols7_0 : List Nat := columnHints% 39 9 25
private theorem check7_0 : sample.check ((9,25),3367) entries=true := by
  apply check_from_cache sample ((9,25),3367) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 39 9 26
private theorem check7_1 : sample.check ((9,26),3480) entries=true := by
  apply check_from_cache sample ((9,26),3480) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 39 9 27
private theorem check7_2 : sample.check ((9,27),3588) entries=true := by
  apply check_from_cache sample ((9,27),3588) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 39 9 28
private theorem check7_3 : sample.check ((9,28),3660) entries=true := by
  apply check_from_cache sample ((9,28),3660) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 39 9 29
private theorem check7_4 : sample.check ((9,29),3724) entries=true := by
  apply check_from_cache sample ((9,29),3724) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 39 9 30
private theorem check7_5 : sample.check ((9,30),3750) entries=true := by
  apply check_from_cache sample ((9,30),3750) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 39 9 31
private theorem check7_6 : sample.check ((9,31),3765) entries=true := by
  apply check_from_cache sample ((9,31),3765) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 39 9 32
private theorem check7_7 : sample.check ((9,32),3740) entries=true := by
  apply check_from_cache sample ((9,32),3740) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 39 9 33
private theorem check7_8 : sample.check ((9,33),3701) entries=true := by
  apply check_from_cache sample ((9,33),3701) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 39 9 34
private theorem check7_9 : sample.check ((9,34),3620) entries=true := by
  apply check_from_cache sample ((9,34),3620) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 39 9 35
private theorem check7_10 : sample.check ((9,35),3522) entries=true := by
  apply check_from_cache sample ((9,35),3522) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 39 9 36
private theorem check7_11 : sample.check ((9,36),3380) entries=true := by
  apply check_from_cache sample ((9,36),3380) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,25),3367) entries && (sample.check ((9,26),3480) entries && (sample.check ((9,27),3588) entries && (sample.check ((9,28),3660) entries && (sample.check ((9,29),3724) entries && (sample.check ((9,30),3750) entries && (sample.check ((9,31),3765) entries && (sample.check ((9,32),3740) entries && (sample.check ((9,33),3701) entries && (sample.check ((9,34),3620) entries && (sample.check ((9,35),3522) entries && (sample.check ((9,36),3380) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N39
