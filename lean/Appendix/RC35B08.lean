import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols8_0 : List Nat := columnHints% 35 6 31
private theorem check8_0 : sample.check ((6,31),2564) entries=true := by
  apply check_from_cache sample ((6,31),2564) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 35 6 32
private theorem check8_1 : sample.check ((6,32),2471) entries=true := by
  apply check_from_cache sample ((6,32),2471) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 35 6 33
private theorem check8_2 : sample.check ((6,33),2340) entries=true := by
  apply check_from_cache sample ((6,33),2340) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 35 6 34
private theorem check8_3 : sample.check ((6,34),2191) entries=true := by
  apply check_from_cache sample ((6,34),2191) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 35 7 19
private theorem check8_4 : sample.check ((7,19),2038) entries=true := by
  apply check_from_cache sample ((7,19),2038) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 35 7 20
private theorem check8_5 : sample.check ((7,20),2170) entries=true := by
  apply check_from_cache sample ((7,20),2170) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 35 7 21
private theorem check8_6 : sample.check ((7,21),2303) entries=true := by
  apply check_from_cache sample ((7,21),2303) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 35 7 22
private theorem check8_7 : sample.check ((7,22),2408) entries=true := by
  apply check_from_cache sample ((7,22),2408) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 35 7 23
private theorem check8_8 : sample.check ((7,23),2511) entries=true := by
  apply check_from_cache sample ((7,23),2511) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 35 7 24
private theorem check8_9 : sample.check ((7,24),2584) entries=true := by
  apply check_from_cache sample ((7,24),2584) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 35 7 25
private theorem check8_10 : sample.check ((7,25),2652) entries=true := by
  apply check_from_cache sample ((7,25),2652) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 35 7 26
private theorem check8_11 : sample.check ((7,26),2688) entries=true := by
  apply check_from_cache sample ((7,26),2688) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,31),2564) entries && (sample.check ((6,32),2471) entries && (sample.check ((6,33),2340) entries && (sample.check ((6,34),2191) entries && (sample.check ((7,19),2038) entries && (sample.check ((7,20),2170) entries && (sample.check ((7,21),2303) entries && (sample.check ((7,22),2408) entries && (sample.check ((7,23),2511) entries && (sample.check ((7,24),2584) entries && (sample.check ((7,25),2652) entries && (sample.check ((7,26),2688) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N35
