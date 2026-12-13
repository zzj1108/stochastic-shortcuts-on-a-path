import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols1_0 : List Nat := columnHints% 50 1 42
private theorem check1_0 : sample.check ((1,42),6720) entries=true := by
  apply check_from_cache sample ((1,42),6720) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 50 1 43
private theorem check1_1 : sample.check ((1,43),6644) entries=true := by
  apply check_from_cache sample ((1,43),6644) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 50 1 44
private theorem check1_2 : sample.check ((1,44),6524) entries=true := by
  apply check_from_cache sample ((1,44),6524) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 50 2 32
private theorem check1_3 : sample.check ((2,32),6501) entries=true := by
  apply check_from_cache sample ((2,32),6501) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 50 2 33
private theorem check1_4 : sample.check ((2,33),6640) entries=true := by
  apply check_from_cache sample ((2,33),6640) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 50 2 34
private theorem check1_5 : sample.check ((2,34),6778) entries=true := by
  apply check_from_cache sample ((2,34),6778) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 50 2 35
private theorem check1_6 : sample.check ((2,35),6880) entries=true := by
  apply check_from_cache sample ((2,35),6880) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 50 2 36
private theorem check1_7 : sample.check ((2,36),6978) entries=true := by
  apply check_from_cache sample ((2,36),6978) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 50 2 37
private theorem check1_8 : sample.check ((2,37),7038) entries=true := by
  apply check_from_cache sample ((2,37),7038) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 50 2 38
private theorem check1_9 : sample.check ((2,38),7091) entries=true := by
  apply check_from_cache sample ((2,38),7091) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 50 2 39
private theorem check1_10 : sample.check ((2,39),7104) entries=true := by
  apply check_from_cache sample ((2,39),7104) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 50 2 40
private theorem check1_11 : sample.check ((2,40),7107) entries=true := by
  apply check_from_cache sample ((2,40),7107) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,42),6720) entries && (sample.check ((1,43),6644) entries && (sample.check ((1,44),6524) entries && (sample.check ((2,32),6501) entries && (sample.check ((2,33),6640) entries && (sample.check ((2,34),6778) entries && (sample.check ((2,35),6880) entries && (sample.check ((2,36),6978) entries && (sample.check ((2,37),7038) entries && (sample.check ((2,38),7091) entries && (sample.check ((2,39),7104) entries && (sample.check ((2,40),7107) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N50
