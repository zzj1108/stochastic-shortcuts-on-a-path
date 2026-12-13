import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols12_0 : List Nat := columnHints% 44 8 28
private theorem check12_0 : sample.check ((8,28),4965) entries=true := by
  apply check_from_cache sample ((8,28),4965) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 44 8 29
private theorem check12_1 : sample.check ((8,29),5100) entries=true := by
  apply check_from_cache sample ((8,29),5100) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 44 8 30
private theorem check12_2 : sample.check ((8,30),5231) entries=true := by
  apply check_from_cache sample ((8,30),5231) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 44 8 31
private theorem check12_3 : sample.check ((8,31),5324) entries=true := by
  apply check_from_cache sample ((8,31),5324) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 44 8 32
private theorem check12_4 : sample.check ((8,32),5410) entries=true := by
  apply check_from_cache sample ((8,32),5410) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 44 8 33
private theorem check12_5 : sample.check ((8,33),5456) entries=true := by
  apply check_from_cache sample ((8,33),5456) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 44 8 34
private theorem check12_6 : sample.check ((8,34),5492) entries=true := by
  apply check_from_cache sample ((8,34),5492) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 44 8 35
private theorem check12_7 : sample.check ((8,35),5486) entries=true := by
  apply check_from_cache sample ((8,35),5486) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 44 8 36
private theorem check12_8 : sample.check ((8,36),5467) entries=true := by
  apply check_from_cache sample ((8,36),5467) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 44 8 37
private theorem check12_9 : sample.check ((8,37),5404) entries=true := by
  apply check_from_cache sample ((8,37),5404) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 44 8 38
private theorem check12_10 : sample.check ((8,38),5325) entries=true := by
  apply check_from_cache sample ((8,38),5325) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 44 8 39
private theorem check12_11 : sample.check ((8,39),5200) entries=true := by
  apply check_from_cache sample ((8,39),5200) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,28),4965) entries && (sample.check ((8,29),5100) entries && (sample.check ((8,30),5231) entries && (sample.check ((8,31),5324) entries && (sample.check ((8,32),5410) entries && (sample.check ((8,33),5456) entries && (sample.check ((8,34),5492) entries && (sample.check ((8,35),5486) entries && (sample.check ((8,36),5467) entries && (sample.check ((8,37),5404) entries && (sample.check ((8,38),5325) entries && (sample.check ((8,39),5200) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N44
