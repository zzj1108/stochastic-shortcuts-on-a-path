import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols12_0 : List Nat := columnHints% 47 10 33
private theorem check12_0 : sample.check ((10,33),6468) entries=true := by
  apply check_from_cache sample ((10,33),6468) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 47 10 34
private theorem check12_1 : sample.check ((10,34),6578) entries=true := by
  apply check_from_cache sample ((10,34),6578) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 47 10 35
private theorem check12_2 : sample.check ((10,35),6644) entries=true := by
  apply check_from_cache sample ((10,35),6644) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 47 10 36
private theorem check12_3 : sample.check ((10,36),6699) entries=true := by
  apply check_from_cache sample ((10,36),6699) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 47 10 37
private theorem check12_4 : sample.check ((10,37),6708) entries=true := by
  apply check_from_cache sample ((10,37),6708) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 47 10 38
private theorem check12_5 : sample.check ((10,38),6703) entries=true := by
  apply check_from_cache sample ((10,38),6703) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 47 10 39
private theorem check12_6 : sample.check ((10,39),6650) entries=true := by
  apply check_from_cache sample ((10,39),6650) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 47 10 40
private theorem check12_7 : sample.check ((10,40),6580) entries=true := by
  apply check_from_cache sample ((10,40),6580) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 47 10 41
private theorem check12_8 : sample.check ((10,41),6460) entries=true := by
  apply check_from_cache sample ((10,41),6460) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 47 10 42
private theorem check12_9 : sample.check ((10,42),6320) entries=true := by
  apply check_from_cache sample ((10,42),6320) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 47 10 43
private theorem check12_10 : sample.check ((10,43),6128) entries=true := by
  apply check_from_cache sample ((10,43),6128) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 47 10 44
private theorem check12_11 : sample.check ((10,44),5913) entries=true := by
  apply check_from_cache sample ((10,44),5913) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,33),6468) entries && (sample.check ((10,34),6578) entries && (sample.check ((10,35),6644) entries && (sample.check ((10,36),6699) entries && (sample.check ((10,37),6708) entries && (sample.check ((10,38),6703) entries && (sample.check ((10,39),6650) entries && (sample.check ((10,40),6580) entries && (sample.check ((10,41),6460) entries && (sample.check ((10,42),6320) entries && (sample.check ((10,43),6128) entries && (sample.check ((10,44),5913) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N47
