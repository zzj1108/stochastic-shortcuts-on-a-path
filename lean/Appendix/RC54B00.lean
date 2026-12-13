import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols0_0 : List Nat := columnHints% 54 1 38
private theorem check0_0 : sample.check ((1,38),8292) entries=true := by
  apply check_from_cache sample ((1,38),8292) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 54 1 39
private theorem check0_1 : sample.check ((1,39),8403) entries=true := by
  apply check_from_cache sample ((1,39),8403) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 54 1 40
private theorem check0_2 : sample.check ((1,40),8474) entries=true := by
  apply check_from_cache sample ((1,40),8474) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 54 1 41
private theorem check0_3 : sample.check ((1,41),8538) entries=true := by
  apply check_from_cache sample ((1,41),8538) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 54 1 42
private theorem check0_4 : sample.check ((1,42),8560) entries=true := by
  apply check_from_cache sample ((1,42),8560) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 54 1 43
private theorem check0_5 : sample.check ((1,43),8572) entries=true := by
  apply check_from_cache sample ((1,43),8572) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 54 1 44
private theorem check0_6 : sample.check ((1,44),8540) entries=true := by
  apply check_from_cache sample ((1,44),8540) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 54 1 45
private theorem check0_7 : sample.check ((1,45),8495) entries=true := by
  apply check_from_cache sample ((1,45),8495) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 54 1 46
private theorem check0_8 : sample.check ((1,46),8404) entries=true := by
  apply check_from_cache sample ((1,46),8404) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 54 1 47
private theorem check0_9 : sample.check ((1,47),8297) entries=true := by
  apply check_from_cache sample ((1,47),8297) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 54 2 35
private theorem check0_10 : sample.check ((2,35),8224) entries=true := by
  apply check_from_cache sample ((2,35),8224) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 54 2 36
private theorem check0_11 : sample.check ((2,36),8398) entries=true := by
  apply check_from_cache sample ((2,36),8398) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,38),8292) entries && (sample.check ((1,39),8403) entries && (sample.check ((1,40),8474) entries && (sample.check ((1,41),8538) entries && (sample.check ((1,42),8560) entries && (sample.check ((1,43),8572) entries && (sample.check ((1,44),8540) entries && (sample.check ((1,45),8495) entries && (sample.check ((1,46),8404) entries && (sample.check ((1,47),8297) entries && (sample.check ((2,35),8224) entries && (sample.check ((2,36),8398) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N54
