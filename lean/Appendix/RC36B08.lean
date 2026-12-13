import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols8_0 : List Nat := columnHints% 36 7 25
private theorem check8_0 : sample.check ((7,25),2852) entries=true := by
  apply check_from_cache sample ((7,25),2852) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 36 7 26
private theorem check8_1 : sample.check ((7,26),2904) entries=true := by
  apply check_from_cache sample ((7,26),2904) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 36 7 27
private theorem check8_2 : sample.check ((7,27),2949) entries=true := by
  apply check_from_cache sample ((7,27),2949) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 36 7 28
private theorem check8_3 : sample.check ((7,28),2960) entries=true := by
  apply check_from_cache sample ((7,28),2960) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 36 7 29
private theorem check8_4 : sample.check ((7,29),2961) entries=true := by
  apply check_from_cache sample ((7,29),2961) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 36 7 30
private theorem check8_5 : sample.check ((7,30),2926) entries=true := by
  apply check_from_cache sample ((7,30),2926) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 36 7 31
private theorem check8_6 : sample.check ((7,31),2878) entries=true := by
  apply check_from_cache sample ((7,31),2878) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 36 7 32
private theorem check8_7 : sample.check ((7,32),2792) entries=true := by
  apply check_from_cache sample ((7,32),2792) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 36 7 33
private theorem check8_8 : sample.check ((7,33),2690) entries=true := by
  apply check_from_cache sample ((7,33),2690) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 36 7 34
private theorem check8_9 : sample.check ((7,34),2548) entries=true := by
  apply check_from_cache sample ((7,34),2548) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 36 7 35
private theorem check8_10 : sample.check ((7,35),2387) entries=true := by
  apply check_from_cache sample ((7,35),2387) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 36 8 21
private theorem check8_11 : sample.check ((8,21),2380) entries=true := by
  apply check_from_cache sample ((8,21),2380) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,25),2852) entries && (sample.check ((7,26),2904) entries && (sample.check ((7,27),2949) entries && (sample.check ((7,28),2960) entries && (sample.check ((7,29),2961) entries && (sample.check ((7,30),2926) entries && (sample.check ((7,31),2878) entries && (sample.check ((7,32),2792) entries && (sample.check ((7,33),2690) entries && (sample.check ((7,34),2548) entries && (sample.check ((7,35),2387) entries && (sample.check ((8,21),2380) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N36
