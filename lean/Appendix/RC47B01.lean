import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols1_0 : List Nat := columnHints% 47 2 36
private theorem check1_0 : sample.check ((2,36),5913) entries=true := by
  apply check_from_cache sample ((2,36),5913) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 47 2 37
private theorem check1_1 : sample.check ((2,37),5916) entries=true := by
  apply check_from_cache sample ((2,37),5916) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 47 2 38
private theorem check1_2 : sample.check ((2,38),5909) entries=true := by
  apply check_from_cache sample ((2,38),5909) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 47 2 39
private theorem check1_3 : sample.check ((2,39),5862) entries=true := by
  apply check_from_cache sample ((2,39),5862) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 47 2 40
private theorem check1_4 : sample.check ((2,40),5802) entries=true := by
  apply check_from_cache sample ((2,40),5802) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 47 2 41
private theorem check1_5 : sample.check ((2,41),5700) entries=true := by
  apply check_from_cache sample ((2,41),5700) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 47 2 42
private theorem check1_6 : sample.check ((2,42),5582) entries=true := by
  apply check_from_cache sample ((2,42),5582) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 47 3 30
private theorem check1_7 : sample.check ((3,30),5616) entries=true := by
  apply check_from_cache sample ((3,30),5616) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 47 3 31
private theorem check1_8 : sample.check ((3,31),5758) entries=true := by
  apply check_from_cache sample ((3,31),5758) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 47 3 32
private theorem check1_9 : sample.check ((3,32),5866) entries=true := by
  apply check_from_cache sample ((3,32),5866) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 47 3 33
private theorem check1_10 : sample.check ((3,33),5971) entries=true := by
  apply check_from_cache sample ((3,33),5971) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 47 3 34
private theorem check1_11 : sample.check ((3,34),6040) entries=true := by
  apply check_from_cache sample ((3,34),6040) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,36),5913) entries && (sample.check ((2,37),5916) entries && (sample.check ((2,38),5909) entries && (sample.check ((2,39),5862) entries && (sample.check ((2,40),5802) entries && (sample.check ((2,41),5700) entries && (sample.check ((2,42),5582) entries && (sample.check ((3,30),5616) entries && (sample.check ((3,31),5758) entries && (sample.check ((3,32),5866) entries && (sample.check ((3,33),5971) entries && (sample.check ((3,34),6040) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N47
