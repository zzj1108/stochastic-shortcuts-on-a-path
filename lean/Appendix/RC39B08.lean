import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private theorem check8_0 : sample.check ((10,25),3276) entries=true := by decide +kernel
private def cols8_1 : List Nat := columnHints% 39 10 26
private theorem check8_1 : sample.check ((10,26),3412) entries=true := by
  apply check_from_cache sample ((10,26),3412) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 39 10 27
private theorem check8_2 : sample.check ((10,27),3512) entries=true := by
  apply check_from_cache sample ((10,27),3512) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 39 10 28
private theorem check8_3 : sample.check ((10,28),3605) entries=true := by
  apply check_from_cache sample ((10,28),3605) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 39 10 29
private theorem check8_4 : sample.check ((10,29),3660) entries=true := by
  apply check_from_cache sample ((10,29),3660) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 39 10 30
private theorem check8_5 : sample.check ((10,30),3705) entries=true := by
  apply check_from_cache sample ((10,30),3705) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 39 10 31
private theorem check8_6 : sample.check ((10,31),3710) entries=true := by
  apply check_from_cache sample ((10,31),3710) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 39 10 32
private theorem check8_7 : sample.check ((10,32),3702) entries=true := by
  apply check_from_cache sample ((10,32),3702) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 39 10 33
private theorem check8_8 : sample.check ((10,33),3652) entries=true := by
  apply check_from_cache sample ((10,33),3652) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 39 10 34
private theorem check8_9 : sample.check ((10,34),3586) entries=true := by
  apply check_from_cache sample ((10,34),3586) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 39 10 35
private theorem check8_10 : sample.check ((10,35),3476) entries=true := by
  apply check_from_cache sample ((10,35),3476) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_11 : sample.check ((10,36),3347) entries=true := by decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,25),3276) entries && (sample.check ((10,26),3412) entries && (sample.check ((10,27),3512) entries && (sample.check ((10,28),3605) entries && (sample.check ((10,29),3660) entries && (sample.check ((10,30),3705) entries && (sample.check ((10,31),3710) entries && (sample.check ((10,32),3702) entries && (sample.check ((10,33),3652) entries && (sample.check ((10,34),3586) entries && (sample.check ((10,35),3476) entries && (sample.check ((10,36),3347) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N39
