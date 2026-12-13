import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols1_0 : List Nat := columnHints% 43 1 38
private theorem check1_0 : sample.check ((1,38),4134) entries=true := by
  apply check_from_cache sample ((1,38),4134) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 43 2 27
private theorem check1_1 : sample.check ((2,27),4100) entries=true := by
  apply check_from_cache sample ((2,27),4100) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 43 2 28
private theorem check1_2 : sample.check ((2,28),4223) entries=true := by
  apply check_from_cache sample ((2,28),4223) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 43 2 29
private theorem check1_3 : sample.check ((2,29),4316) entries=true := by
  apply check_from_cache sample ((2,29),4316) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 43 2 30
private theorem check1_4 : sample.check ((2,30),4407) entries=true := by
  apply check_from_cache sample ((2,30),4407) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 43 2 31
private theorem check1_5 : sample.check ((2,31),4466) entries=true := by
  apply check_from_cache sample ((2,31),4466) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 43 2 32
private theorem check1_6 : sample.check ((2,32),4520) entries=true := by
  apply check_from_cache sample ((2,32),4520) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 43 2 33
private theorem check1_7 : sample.check ((2,33),4540) entries=true := by
  apply check_from_cache sample ((2,33),4540) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 43 2 34
private theorem check1_8 : sample.check ((2,34),4552) entries=true := by
  apply check_from_cache sample ((2,34),4552) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 43 2 35
private theorem check1_9 : sample.check ((2,35),4528) entries=true := by
  apply check_from_cache sample ((2,35),4528) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 43 2 36
private theorem check1_10 : sample.check ((2,36),4493) entries=true := by
  apply check_from_cache sample ((2,36),4493) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 43 2 37
private theorem check1_11 : sample.check ((2,37),4420) entries=true := by
  apply check_from_cache sample ((2,37),4420) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,38),4134) entries && (sample.check ((2,27),4100) entries && (sample.check ((2,28),4223) entries && (sample.check ((2,29),4316) entries && (sample.check ((2,30),4407) entries && (sample.check ((2,31),4466) entries && (sample.check ((2,32),4520) entries && (sample.check ((2,33),4540) entries && (sample.check ((2,34),4552) entries && (sample.check ((2,35),4528) entries && (sample.check ((2,36),4493) entries && (sample.check ((2,37),4420) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N43
