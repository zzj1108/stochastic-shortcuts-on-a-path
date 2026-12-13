import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols0_0 : List Nat := columnHints% 41 0 31
private theorem check0_0 : sample.check ((0,31),3520) entries=true := by
  apply check_from_cache sample ((0,31),3520) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 41 0 32
private theorem check0_1 : sample.check ((0,32),3544) entries=true := by
  apply check_from_cache sample ((0,32),3544) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 41 0 33
private theorem check0_2 : sample.check ((0,33),3536) entries=true := by
  apply check_from_cache sample ((0,33),3536) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 41 0 34
private theorem check0_3 : sample.check ((0,34),3519) entries=true := by
  apply check_from_cache sample ((0,34),3519) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 41 1 27
private theorem check0_4 : sample.check ((1,27),3510) entries=true := by
  apply check_from_cache sample ((1,27),3510) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 41 1 28
private theorem check0_5 : sample.check ((1,28),3588) entries=true := by
  apply check_from_cache sample ((1,28),3588) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 41 1 29
private theorem check0_6 : sample.check ((1,29),3664) entries=true := by
  apply check_from_cache sample ((1,29),3664) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 41 1 30
private theorem check0_7 : sample.check ((1,30),3710) entries=true := by
  apply check_from_cache sample ((1,30),3710) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 41 1 31
private theorem check0_8 : sample.check ((1,31),3751) entries=true := by
  apply check_from_cache sample ((1,31),3751) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 41 1 32
private theorem check0_9 : sample.check ((1,32),3760) entries=true := by
  apply check_from_cache sample ((1,32),3760) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 41 1 33
private theorem check0_10 : sample.check ((1,33),3761) entries=true := by
  apply check_from_cache sample ((1,33),3761) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 41 1 34
private theorem check0_11 : sample.check ((1,34),3728) entries=true := by
  apply check_from_cache sample ((1,34),3728) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,31),3520) entries && (sample.check ((0,32),3544) entries && (sample.check ((0,33),3536) entries && (sample.check ((0,34),3519) entries && (sample.check ((1,27),3510) entries && (sample.check ((1,28),3588) entries && (sample.check ((1,29),3664) entries && (sample.check ((1,30),3710) entries && (sample.check ((1,31),3751) entries && (sample.check ((1,32),3760) entries && (sample.check ((1,33),3761) entries && (sample.check ((1,34),3728) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N41
