import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private def cols1_0 : List Nat := columnHints% 52 6 42
private theorem check1_0 : sample.check ((6,42),8859) entries=true := by
  apply check_from_cache sample ((6,42),8859) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 52 6 43
private theorem check1_1 : sample.check ((6,43),8796) entries=true := by
  apply check_from_cache sample ((6,43),8796) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 52 6 44
private theorem check1_2 : sample.check ((6,44),8717) entries=true := by
  apply check_from_cache sample ((6,44),8717) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check1_3 : sample.check ((6,45),8588) entries=true := by decide +kernel
private def cols1_4 : List Nat := columnHints% 52 7 36
private theorem check1_4 : sample.check ((7,36),8680) entries=true := by
  apply check_from_cache sample ((7,36),8680) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 52 7 37
private theorem check1_5 : sample.check ((7,37),8807) entries=true := by
  apply check_from_cache sample ((7,37),8807) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 52 7 38
private theorem check1_6 : sample.check ((7,38),8890) entries=true := by
  apply check_from_cache sample ((7,38),8890) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 52 7 39
private theorem check1_7 : sample.check ((7,39),8964) entries=true := by
  apply check_from_cache sample ((7,39),8964) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 52 7 40
private theorem check1_8 : sample.check ((7,40),8992) entries=true := by
  apply check_from_cache sample ((7,40),8992) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 52 7 41
private theorem check1_9 : sample.check ((7,41),9008) entries=true := by
  apply check_from_cache sample ((7,41),9008) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 52 7 42
private theorem check1_10 : sample.check ((7,42),8976) entries=true := by
  apply check_from_cache sample ((7,42),8976) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 52 7 43
private theorem check1_11 : sample.check ((7,43),8929) entries=true := by
  apply check_from_cache sample ((7,43),8929) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,42),8859) entries && (sample.check ((6,43),8796) entries && (sample.check ((6,44),8717) entries && (sample.check ((6,45),8588) entries && (sample.check ((7,36),8680) entries && (sample.check ((7,37),8807) entries && (sample.check ((7,38),8890) entries && (sample.check ((7,39),8964) entries && (sample.check ((7,40),8992) entries && (sample.check ((7,41),9008) entries && (sample.check ((7,42),8976) entries && (sample.check ((7,43),8929) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N52
