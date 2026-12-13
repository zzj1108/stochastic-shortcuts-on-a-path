import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols1_0 : List Nat := columnHints% 44 1 29
private theorem check1_0 : sample.check ((1,29),4333) entries=true := by
  apply check_from_cache sample ((1,29),4333) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 44 1 30
private theorem check1_1 : sample.check ((1,30),4424) entries=true := by
  apply check_from_cache sample ((1,30),4424) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 44 1 31
private theorem check1_2 : sample.check ((1,31),4513) entries=true := by
  apply check_from_cache sample ((1,31),4513) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 44 1 32
private theorem check1_3 : sample.check ((1,32),4570) entries=true := by
  apply check_from_cache sample ((1,32),4570) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 44 1 33
private theorem check1_4 : sample.check ((1,33),4622) entries=true := by
  apply check_from_cache sample ((1,33),4622) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 44 1 34
private theorem check1_5 : sample.check ((1,34),4640) entries=true := by
  apply check_from_cache sample ((1,34),4640) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 44 1 35
private theorem check1_6 : sample.check ((1,35),4650) entries=true := by
  apply check_from_cache sample ((1,35),4650) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 44 1 36
private theorem check1_7 : sample.check ((1,36),4624) entries=true := by
  apply check_from_cache sample ((1,36),4624) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 44 1 37
private theorem check1_8 : sample.check ((1,37),4587) entries=true := by
  apply check_from_cache sample ((1,37),4587) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 44 1 38
private theorem check1_9 : sample.check ((1,38),4512) entries=true := by
  apply check_from_cache sample ((1,38),4512) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 44 1 39
private theorem check1_10 : sample.check ((1,39),4423) entries=true := by
  apply check_from_cache sample ((1,39),4423) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 44 1 40
private theorem check1_11 : sample.check ((1,40),4294) entries=true := by
  apply check_from_cache sample ((1,40),4294) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,29),4333) entries && (sample.check ((1,30),4424) entries && (sample.check ((1,31),4513) entries && (sample.check ((1,32),4570) entries && (sample.check ((1,33),4622) entries && (sample.check ((1,34),4640) entries && (sample.check ((1,35),4650) entries && (sample.check ((1,36),4624) entries && (sample.check ((1,37),4587) entries && (sample.check ((1,38),4512) entries && (sample.check ((1,39),4423) entries && (sample.check ((1,40),4294) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N44
