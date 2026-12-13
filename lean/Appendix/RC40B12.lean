import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols12_0 : List Nat := columnHints% 40 8 23
private theorem check12_0 : sample.check ((8,23),3304) entries=true := by
  apply check_from_cache sample ((8,23),3304) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 40 8 24
private theorem check12_1 : sample.check ((8,24),3476) entries=true := by
  apply check_from_cache sample ((8,24),3476) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 40 8 25
private theorem check12_2 : sample.check ((8,25),3616) entries=true := by
  apply check_from_cache sample ((8,25),3616) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 40 8 26
private theorem check12_3 : sample.check ((8,26),3754) entries=true := by
  apply check_from_cache sample ((8,26),3754) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 40 8 27
private theorem check12_4 : sample.check ((8,27),3858) entries=true := by
  apply check_from_cache sample ((8,27),3858) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 40 8 28
private theorem check12_5 : sample.check ((8,28),3957) entries=true := by
  apply check_from_cache sample ((8,28),3957) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 40 8 29
private theorem check12_6 : sample.check ((8,29),4020) entries=true := by
  apply check_from_cache sample ((8,29),4020) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 40 8 30
private theorem check12_7 : sample.check ((8,30),4075) entries=true := by
  apply check_from_cache sample ((8,30),4075) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 40 8 31
private theorem check12_8 : sample.check ((8,31),4092) entries=true := by
  apply check_from_cache sample ((8,31),4092) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 40 8 32
private theorem check12_9 : sample.check ((8,32),4098) entries=true := by
  apply check_from_cache sample ((8,32),4098) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 40 8 33
private theorem check12_10 : sample.check ((8,33),4064) entries=true := by
  apply check_from_cache sample ((8,33),4064) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 40 8 34
private theorem check12_11 : sample.check ((8,34),4016) entries=true := by
  apply check_from_cache sample ((8,34),4016) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,23),3304) entries && (sample.check ((8,24),3476) entries && (sample.check ((8,25),3616) entries && (sample.check ((8,26),3754) entries && (sample.check ((8,27),3858) entries && (sample.check ((8,28),3957) entries && (sample.check ((8,29),4020) entries && (sample.check ((8,30),4075) entries && (sample.check ((8,31),4092) entries && (sample.check ((8,32),4098) entries && (sample.check ((8,33),4064) entries && (sample.check ((8,34),4016) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N40
