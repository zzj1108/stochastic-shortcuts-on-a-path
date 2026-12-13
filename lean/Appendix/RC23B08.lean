import Appendix.RC23Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
private def cols8_0 : List Nat := columnHints% 23 7 21
private theorem check8_0 : sample.check ((7,21),623) entries=true := by
  apply check_from_cache sample ((7,21),623) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 23 7 22
private theorem check8_1 : sample.check ((7,22),560) entries=true := by
  apply check_from_cache sample ((7,22),560) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_2 : sample.check ((8,13),398) entries=true := by decide +kernel
private theorem check8_3 : sample.check ((8,14),478) entries=true := by decide +kernel
private def cols8_4 : List Nat := columnHints% 23 8 15
private theorem check8_4 : sample.check ((8,15),536) entries=true := by
  apply check_from_cache sample ((8,15),536) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 23 8 16
private theorem check8_5 : sample.check ((8,16),590) entries=true := by
  apply check_from_cache sample ((8,16),590) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 23 8 17
private theorem check8_6 : sample.check ((8,17),620) entries=true := by
  apply check_from_cache sample ((8,17),620) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 23 8 18
private theorem check8_7 : sample.check ((8,18),643) entries=true := by
  apply check_from_cache sample ((8,18),643) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 23 8 19
private theorem check8_8 : sample.check ((8,19),640) entries=true := by
  apply check_from_cache sample ((8,19),640) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 23 8 20
private theorem check8_9 : sample.check ((8,20),627) entries=true := by
  apply check_from_cache sample ((8,20),627) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 23 8 21
private theorem check8_10 : sample.check ((8,21),586) entries=true := by
  apply check_from_cache sample ((8,21),586) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 23 8 22
private theorem check8_11 : sample.check ((8,22),532) entries=true := by
  apply check_from_cache sample ((8,22),532) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,21),623) entries && (sample.check ((7,22),560) entries && (sample.check ((8,13),398) entries && (sample.check ((8,14),478) entries && (sample.check ((8,15),536) entries && (sample.check ((8,16),590) entries && (sample.check ((8,17),620) entries && (sample.check ((8,18),643) entries && (sample.check ((8,19),640) entries && (sample.check ((8,20),627) entries && (sample.check ((8,21),586) entries && (sample.check ((8,22),532) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N23
