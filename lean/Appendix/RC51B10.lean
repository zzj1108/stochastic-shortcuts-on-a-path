import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols10_0 : List Nat := columnHints% 51 9 40
private theorem check10_0 : sample.check ((9,40),8620) entries=true := by
  apply check_from_cache sample ((9,40),8620) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 51 9 41
private theorem check10_1 : sample.check ((9,41),8615) entries=true := by
  apply check_from_cache sample ((9,41),8615) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 51 9 42
private theorem check10_2 : sample.check ((9,42),8560) entries=true := by
  apply check_from_cache sample ((9,42),8560) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 51 9 43
private theorem check10_3 : sample.check ((9,43),8488) entries=true := by
  apply check_from_cache sample ((9,43),8488) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 51 9 44
private theorem check10_4 : sample.check ((9,44),8364) entries=true := by
  apply check_from_cache sample ((9,44),8364) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 51 9 45
private theorem check10_5 : sample.check ((9,45),8220) entries=true := by
  apply check_from_cache sample ((9,45),8220) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 51 9 46
private theorem check10_6 : sample.check ((9,46),8022) entries=true := by
  apply check_from_cache sample ((9,46),8022) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 51 9 47
private theorem check10_7 : sample.check ((9,47),7801) entries=true := by
  apply check_from_cache sample ((9,47),7801) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 51 9 48
private theorem check10_8 : sample.check ((9,48),7524) entries=true := by
  apply check_from_cache sample ((9,48),7524) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 51 10 31
private theorem check10_9 : sample.check ((10,31),7430) entries=true := by
  apply check_from_cache sample ((10,31),7430) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 51 10 32
private theorem check10_10 : sample.check ((10,32),7674) entries=true := by
  apply check_from_cache sample ((10,32),7674) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 51 10 33
private theorem check10_11 : sample.check ((10,33),7876) entries=true := by
  apply check_from_cache sample ((10,33),7876) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,40),8620) entries && (sample.check ((9,41),8615) entries && (sample.check ((9,42),8560) entries && (sample.check ((9,43),8488) entries && (sample.check ((9,44),8364) entries && (sample.check ((9,45),8220) entries && (sample.check ((9,46),8022) entries && (sample.check ((9,47),7801) entries && (sample.check ((9,48),7524) entries && (sample.check ((10,31),7430) entries && (sample.check ((10,32),7674) entries && (sample.check ((10,33),7876) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N51
