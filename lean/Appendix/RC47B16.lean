import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols16_0 : List Nat := columnHints% 47 13 31
private theorem check16_0 : sample.check ((13,31),5868) entries=true := by
  apply check_from_cache sample ((13,31),5868) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 47 13 32
private theorem check16_1 : sample.check ((13,32),6036) entries=true := by
  apply check_from_cache sample ((13,32),6036) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 47 13 33
private theorem check16_2 : sample.check ((13,33),6196) entries=true := by
  apply check_from_cache sample ((13,33),6196) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 47 13 34
private theorem check16_3 : sample.check ((13,34),6310) entries=true := by
  apply check_from_cache sample ((13,34),6310) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 47 13 35
private theorem check16_4 : sample.check ((13,35),6413) entries=true := by
  apply check_from_cache sample ((13,35),6413) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 47 13 36
private theorem check16_5 : sample.check ((13,36),6468) entries=true := by
  apply check_from_cache sample ((13,36),6468) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 47 13 37
private theorem check16_6 : sample.check ((13,37),6509) entries=true := by
  apply check_from_cache sample ((13,37),6509) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 47 13 38
private theorem check16_7 : sample.check ((13,38),6500) entries=true := by
  apply check_from_cache sample ((13,38),6500) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 47 13 39
private theorem check16_8 : sample.check ((13,39),6474) entries=true := by
  apply check_from_cache sample ((13,39),6474) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 47 13 40
private theorem check16_9 : sample.check ((13,40),6396) entries=true := by
  apply check_from_cache sample ((13,40),6396) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 47 13 41
private theorem check16_10 : sample.check ((13,41),6298) entries=true := by
  apply check_from_cache sample ((13,41),6298) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 47 13 42
private theorem check16_11 : sample.check ((13,42),6146) entries=true := by
  apply check_from_cache sample ((13,42),6146) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,31),5868) entries && (sample.check ((13,32),6036) entries && (sample.check ((13,33),6196) entries && (sample.check ((13,34),6310) entries && (sample.check ((13,35),6413) entries && (sample.check ((13,36),6468) entries && (sample.check ((13,37),6509) entries && (sample.check ((13,38),6500) entries && (sample.check ((13,39),6474) entries && (sample.check ((13,40),6396) entries && (sample.check ((13,41),6298) entries && (sample.check ((13,42),6146) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N47
