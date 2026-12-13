import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols2_0 : List Nat := columnHints% 54 2 49
private theorem check2_0 : sample.check ((2,49),8280) entries=true := by
  apply check_from_cache sample ((2,49),8280) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 54 3 34
private theorem check2_1 : sample.check ((3,34),8350) entries=true := by
  apply check_from_cache sample ((3,34),8350) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 54 3 35
private theorem check2_2 : sample.check ((3,35),8546) entries=true := by
  apply check_from_cache sample ((3,35),8546) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 54 3 36
private theorem check2_3 : sample.check ((3,36),8704) entries=true := by
  apply check_from_cache sample ((3,36),8704) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 54 3 37
private theorem check2_4 : sample.check ((3,37),8860) entries=true := by
  apply check_from_cache sample ((3,37),8860) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 54 3 38
private theorem check2_5 : sample.check ((3,38),8976) entries=true := by
  apply check_from_cache sample ((3,38),8976) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 54 3 39
private theorem check2_6 : sample.check ((3,39),9087) entries=true := by
  apply check_from_cache sample ((3,39),9087) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 54 3 40
private theorem check2_7 : sample.check ((3,40),9156) entries=true := by
  apply check_from_cache sample ((3,40),9156) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 54 3 41
private theorem check2_8 : sample.check ((3,41),9217) entries=true := by
  apply check_from_cache sample ((3,41),9217) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 54 3 42
private theorem check2_9 : sample.check ((3,42),9234) entries=true := by
  apply check_from_cache sample ((3,42),9234) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 54 3 43
private theorem check2_10 : sample.check ((3,43),9240) entries=true := by
  apply check_from_cache sample ((3,43),9240) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 54 3 44
private theorem check2_11 : sample.check ((3,44),9200) entries=true := by
  apply check_from_cache sample ((3,44),9200) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,49),8280) entries && (sample.check ((3,34),8350) entries && (sample.check ((3,35),8546) entries && (sample.check ((3,36),8704) entries && (sample.check ((3,37),8860) entries && (sample.check ((3,38),8976) entries && (sample.check ((3,39),9087) entries && (sample.check ((3,40),9156) entries && (sample.check ((3,41),9217) entries && (sample.check ((3,42),9234) entries && (sample.check ((3,43),9240) entries && (sample.check ((3,44),9200) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N54
