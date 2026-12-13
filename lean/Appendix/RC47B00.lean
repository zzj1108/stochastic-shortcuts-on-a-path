import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols0_0 : List Nat := columnHints% 47 1 34
private theorem check0_0 : sample.check ((1,34),5552) entries=true := by
  apply check_from_cache sample ((1,34),5552) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 47 1 35
private theorem check0_1 : sample.check ((1,35),5616) entries=true := by
  apply check_from_cache sample ((1,35),5616) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 47 1 36
private theorem check0_2 : sample.check ((1,36),5644) entries=true := by
  apply check_from_cache sample ((1,36),5644) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 47 1 37
private theorem check0_3 : sample.check ((1,37),5664) entries=true := by
  apply check_from_cache sample ((1,37),5664) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 47 1 38
private theorem check0_4 : sample.check ((1,38),5646) entries=true := by
  apply check_from_cache sample ((1,38),5646) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 47 1 39
private theorem check0_5 : sample.check ((1,39),5617) entries=true := by
  apply check_from_cache sample ((1,39),5617) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 47 1 40
private theorem check0_6 : sample.check ((1,40),5548) entries=true := by
  apply check_from_cache sample ((1,40),5548) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 47 2 31
private theorem check0_7 : sample.check ((2,31),5530) entries=true := by
  apply check_from_cache sample ((2,31),5530) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 47 2 32
private theorem check0_8 : sample.check ((2,32),5652) entries=true := by
  apply check_from_cache sample ((2,32),5652) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 47 2 33
private theorem check0_9 : sample.check ((2,33),5740) entries=true := by
  apply check_from_cache sample ((2,33),5740) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 47 2 34
private theorem check0_10 : sample.check ((2,34),5824) entries=true := by
  apply check_from_cache sample ((2,34),5824) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 47 2 35
private theorem check0_11 : sample.check ((2,35),5872) entries=true := by
  apply check_from_cache sample ((2,35),5872) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,34),5552) entries && (sample.check ((1,35),5616) entries && (sample.check ((1,36),5644) entries && (sample.check ((1,37),5664) entries && (sample.check ((1,38),5646) entries && (sample.check ((1,39),5617) entries && (sample.check ((1,40),5548) entries && (sample.check ((2,31),5530) entries && (sample.check ((2,32),5652) entries && (sample.check ((2,33),5740) entries && (sample.check ((2,34),5824) entries && (sample.check ((2,35),5872) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N47
