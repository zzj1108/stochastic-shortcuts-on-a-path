import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols2_0 : List Nat := columnHints% 48 3 43
private theorem check2_0 : sample.check ((3,43),6138) entries=true := by
  apply check_from_cache sample ((3,43),6138) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 48 4 30
private theorem check2_1 : sample.check ((4,30),6068) entries=true := by
  apply check_from_cache sample ((4,30),6068) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 48 4 31
private theorem check2_2 : sample.check ((4,31),6214) entries=true := by
  apply check_from_cache sample ((4,31),6214) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 48 4 32
private theorem check2_3 : sample.check ((4,32),6359) entries=true := by
  apply check_from_cache sample ((4,32),6359) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 48 4 33
private theorem check2_4 : sample.check ((4,33),6468) entries=true := by
  apply check_from_cache sample ((4,33),6468) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 48 4 34
private theorem check2_5 : sample.check ((4,34),6573) entries=true := by
  apply check_from_cache sample ((4,34),6573) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 48 4 35
private theorem check2_6 : sample.check ((4,35),6640) entries=true := by
  apply check_from_cache sample ((4,35),6640) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 48 4 36
private theorem check2_7 : sample.check ((4,36),6700) entries=true := by
  apply check_from_cache sample ((4,36),6700) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 48 4 37
private theorem check2_8 : sample.check ((4,37),6720) entries=true := by
  apply check_from_cache sample ((4,37),6720) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 48 4 38
private theorem check2_9 : sample.check ((4,38),6730) entries=true := by
  apply check_from_cache sample ((4,38),6730) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 48 4 39
private theorem check2_10 : sample.check ((4,39),6698) entries=true := by
  apply check_from_cache sample ((4,39),6698) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 48 4 40
private theorem check2_11 : sample.check ((4,40),6653) entries=true := by
  apply check_from_cache sample ((4,40),6653) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,43),6138) entries && (sample.check ((4,30),6068) entries && (sample.check ((4,31),6214) entries && (sample.check ((4,32),6359) entries && (sample.check ((4,33),6468) entries && (sample.check ((4,34),6573) entries && (sample.check ((4,35),6640) entries && (sample.check ((4,36),6700) entries && (sample.check ((4,37),6720) entries && (sample.check ((4,38),6730) entries && (sample.check ((4,39),6698) entries && (sample.check ((4,40),6653) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N48
