import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols6_0 : List Nat := columnHints% 48 6 44
private theorem check6_0 : sample.check ((6,44),6385) entries=true := by
  apply check_from_cache sample ((6,44),6385) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 48 6 45
private theorem check6_1 : sample.check ((6,45),6156) entries=true := by
  apply check_from_cache sample ((6,45),6156) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 48 7 29
private theorem check6_2 : sample.check ((7,29),6177) entries=true := by
  apply check_from_cache sample ((7,29),6177) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 48 7 30
private theorem check6_3 : sample.check ((7,30),6358) entries=true := by
  apply check_from_cache sample ((7,30),6358) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 48 7 31
private theorem check6_4 : sample.check ((7,31),6538) entries=true := by
  apply check_from_cache sample ((7,31),6538) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 48 7 32
private theorem check6_5 : sample.check ((7,32),6680) entries=true := by
  apply check_from_cache sample ((7,32),6680) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 48 7 33
private theorem check6_6 : sample.check ((7,33),6818) entries=true := by
  apply check_from_cache sample ((7,33),6818) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 48 7 34
private theorem check6_7 : sample.check ((7,34),6916) entries=true := by
  apply check_from_cache sample ((7,34),6916) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 48 7 35
private theorem check6_8 : sample.check ((7,35),7007) entries=true := by
  apply check_from_cache sample ((7,35),7007) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 48 7 36
private theorem check6_9 : sample.check ((7,36),7056) entries=true := by
  apply check_from_cache sample ((7,36),7056) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 48 7 37
private theorem check6_10 : sample.check ((7,37),7095) entries=true := by
  apply check_from_cache sample ((7,37),7095) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 48 7 38
private theorem check6_11 : sample.check ((7,38),7090) entries=true := by
  apply check_from_cache sample ((7,38),7090) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,44),6385) entries && (sample.check ((6,45),6156) entries && (sample.check ((7,29),6177) entries && (sample.check ((7,30),6358) entries && (sample.check ((7,31),6538) entries && (sample.check ((7,32),6680) entries && (sample.check ((7,33),6818) entries && (sample.check ((7,34),6916) entries && (sample.check ((7,35),7007) entries && (sample.check ((7,36),7056) entries && (sample.check ((7,37),7095) entries && (sample.check ((7,38),7090) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N48
