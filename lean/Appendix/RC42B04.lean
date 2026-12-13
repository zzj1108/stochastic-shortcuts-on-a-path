import Appendix.RC42Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
private def cols4_0 : List Nat := columnHints% 42 9 34
private theorem check4_0 : sample.check ((9,34),4736) entries=true := by
  apply check_from_cache sample ((9,34),4736) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 42 9 35
private theorem check4_1 : sample.check ((9,35),4704) entries=true := by
  apply check_from_cache sample ((9,35),4704) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 42 9 36
private theorem check4_2 : sample.check ((9,36),4628) entries=true := by
  apply check_from_cache sample ((9,36),4628) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 42 9 37
private theorem check4_3 : sample.check ((9,37),4535) entries=true := by
  apply check_from_cache sample ((9,37),4535) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_4 : sample.check ((10,29),4470) entries=true := by decide +kernel
private def cols4_5 : List Nat := columnHints% 42 10 30
private theorem check4_5 : sample.check ((10,30),4575) entries=true := by
  apply check_from_cache sample ((10,30),4575) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 42 10 31
private theorem check4_6 : sample.check ((10,31),4640) entries=true := by
  apply check_from_cache sample ((10,31),4640) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 42 10 32
private theorem check4_7 : sample.check ((10,32),4695) entries=true := by
  apply check_from_cache sample ((10,32),4695) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 42 10 33
private theorem check4_8 : sample.check ((10,33),4708) entries=true := by
  apply check_from_cache sample ((10,33),4708) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 42 10 34
private theorem check4_9 : sample.check ((10,34),4708) entries=true := by
  apply check_from_cache sample ((10,34),4708) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 42 10 35
private theorem check4_10 : sample.check ((10,35),4664) entries=true := by
  apply check_from_cache sample ((10,35),4664) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 42 10 36
private theorem check4_11 : sample.check ((10,36),4604) entries=true := by
  apply check_from_cache sample ((10,36),4604) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,34),4736) entries && (sample.check ((9,35),4704) entries && (sample.check ((9,36),4628) entries && (sample.check ((9,37),4535) entries && (sample.check ((10,29),4470) entries && (sample.check ((10,30),4575) entries && (sample.check ((10,31),4640) entries && (sample.check ((10,32),4695) entries && (sample.check ((10,33),4708) entries && (sample.check ((10,34),4708) entries && (sample.check ((10,35),4664) entries && (sample.check ((10,36),4604) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N42
