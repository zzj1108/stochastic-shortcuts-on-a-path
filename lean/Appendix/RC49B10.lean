import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols10_0 : List Nat := columnHints% 49 9 31
private theorem check10_0 : sample.check ((9,31),6865) entries=true := by
  apply check_from_cache sample ((9,31),6865) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 49 9 32
private theorem check10_1 : sample.check ((9,32),7040) entries=true := by
  apply check_from_cache sample ((9,32),7040) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 49 9 33
private theorem check10_2 : sample.check ((9,33),7211) entries=true := by
  apply check_from_cache sample ((9,33),7211) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 49 9 34
private theorem check10_3 : sample.check ((9,34),7340) entries=true := by
  apply check_from_cache sample ((9,34),7340) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 49 9 35
private theorem check10_4 : sample.check ((9,35),7462) entries=true := by
  apply check_from_cache sample ((9,35),7462) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 49 9 36
private theorem check10_5 : sample.check ((9,36),7540) entries=true := by
  apply check_from_cache sample ((9,36),7540) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 49 9 37
private theorem check10_6 : sample.check ((9,37),7608) entries=true := by
  apply check_from_cache sample ((9,37),7608) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 49 9 38
private theorem check10_7 : sample.check ((9,38),7630) entries=true := by
  apply check_from_cache sample ((9,38),7630) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 49 9 39
private theorem check10_8 : sample.check ((9,39),7639) entries=true := by
  apply check_from_cache sample ((9,39),7639) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 49 9 40
private theorem check10_9 : sample.check ((9,40),7600) entries=true := by
  apply check_from_cache sample ((9,40),7600) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 49 9 41
private theorem check10_10 : sample.check ((9,41),7545) entries=true := by
  apply check_from_cache sample ((9,41),7545) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 49 9 42
private theorem check10_11 : sample.check ((9,42),7440) entries=true := by
  apply check_from_cache sample ((9,42),7440) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,31),6865) entries && (sample.check ((9,32),7040) entries && (sample.check ((9,33),7211) entries && (sample.check ((9,34),7340) entries && (sample.check ((9,35),7462) entries && (sample.check ((9,36),7540) entries && (sample.check ((9,37),7608) entries && (sample.check ((9,38),7630) entries && (sample.check ((9,39),7639) entries && (sample.check ((9,40),7600) entries && (sample.check ((9,41),7545) entries && (sample.check ((9,42),7440) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N49
