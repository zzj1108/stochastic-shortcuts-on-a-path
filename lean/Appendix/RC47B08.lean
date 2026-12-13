import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols8_0 : List Nat := columnHints% 47 7 39
private theorem check8_0 : sample.check ((7,39),6599) entries=true := by
  apply check_from_cache sample ((7,39),6599) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 47 7 40
private theorem check8_1 : sample.check ((7,40),6512) entries=true := by
  apply check_from_cache sample ((7,40),6512) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 47 7 41
private theorem check8_2 : sample.check ((7,41),6408) entries=true := by
  apply check_from_cache sample ((7,41),6408) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 47 7 42
private theorem check8_3 : sample.check ((7,42),6256) entries=true := by
  apply check_from_cache sample ((7,42),6256) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 47 7 43
private theorem check8_4 : sample.check ((7,43),6084) entries=true := by
  apply check_from_cache sample ((7,43),6084) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 47 7 44
private theorem check8_5 : sample.check ((7,44),5862) entries=true := by
  apply check_from_cache sample ((7,44),5862) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 47 7 45
private theorem check8_6 : sample.check ((7,45),5617) entries=true := by
  apply check_from_cache sample ((7,45),5617) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 47 8 28
private theorem check8_7 : sample.check ((8,28),5721) entries=true := by
  apply check_from_cache sample ((8,28),5721) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 47 8 29
private theorem check8_8 : sample.check ((8,29),5910) entries=true := by
  apply check_from_cache sample ((8,29),5910) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 47 8 30
private theorem check8_9 : sample.check ((8,30),6098) entries=true := by
  apply check_from_cache sample ((8,30),6098) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 47 8 31
private theorem check8_10 : sample.check ((8,31),6248) entries=true := by
  apply check_from_cache sample ((8,31),6248) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 47 8 32
private theorem check8_11 : sample.check ((8,32),6394) entries=true := by
  apply check_from_cache sample ((8,32),6394) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,39),6599) entries && (sample.check ((7,40),6512) entries && (sample.check ((7,41),6408) entries && (sample.check ((7,42),6256) entries && (sample.check ((7,43),6084) entries && (sample.check ((7,44),5862) entries && (sample.check ((7,45),5617) entries && (sample.check ((8,28),5721) entries && (sample.check ((8,29),5910) entries && (sample.check ((8,30),6098) entries && (sample.check ((8,31),6248) entries && (sample.check ((8,32),6394) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N47
