import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols12_0 : List Nat := columnHints% 36 10 30
private theorem check12_0 : sample.check ((10,30),2835) entries=true := by
  apply check_from_cache sample ((10,30),2835) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 36 10 31
private theorem check12_1 : sample.check ((10,31),2780) entries=true := by
  apply check_from_cache sample ((10,31),2780) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 36 10 32
private theorem check12_2 : sample.check ((10,32),2709) entries=true := by
  apply check_from_cache sample ((10,32),2709) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 36 10 33
private theorem check12_3 : sample.check ((10,33),2596) entries=true := by
  apply check_from_cache sample ((10,33),2596) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_4 : sample.check ((10,34),2464) entries=true := by decide +kernel
private theorem check12_5 : sample.check ((11,23),2371) entries=true := by decide +kernel
private def cols12_6 : List Nat := columnHints% 36 11 24
private theorem check12_6 : sample.check ((11,24),2488) entries=true := by
  apply check_from_cache sample ((11,24),2488) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 36 11 25
private theorem check12_7 : sample.check ((11,25),2599) entries=true := by
  apply check_from_cache sample ((11,25),2599) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 36 11 26
private theorem check12_8 : sample.check ((11,26),2674) entries=true := by
  apply check_from_cache sample ((11,26),2674) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 36 11 27
private theorem check12_9 : sample.check ((11,27),2740) entries=true := by
  apply check_from_cache sample ((11,27),2740) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 36 11 28
private theorem check12_10 : sample.check ((11,28),2768) entries=true := by
  apply check_from_cache sample ((11,28),2768) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 36 11 29
private theorem check12_11 : sample.check ((11,29),2784) entries=true := by
  apply check_from_cache sample ((11,29),2784) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,30),2835) entries && (sample.check ((10,31),2780) entries && (sample.check ((10,32),2709) entries && (sample.check ((10,33),2596) entries && (sample.check ((10,34),2464) entries && (sample.check ((11,23),2371) entries && (sample.check ((11,24),2488) entries && (sample.check ((11,25),2599) entries && (sample.check ((11,26),2674) entries && (sample.check ((11,27),2740) entries && (sample.check ((11,28),2768) entries && (sample.check ((11,29),2784) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N36
