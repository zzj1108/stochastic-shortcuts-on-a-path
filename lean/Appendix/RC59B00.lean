import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols0_0 : List Nat := columnHints% 59 3 42
private theorem check0_0 : sample.check ((3,42),11704) entries=true := by
  apply check_from_cache sample ((3,42),11704) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 59 3 43
private theorem check0_1 : sample.check ((3,43),11825) entries=true := by
  apply check_from_cache sample ((3,43),11825) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 59 3 44
private theorem check0_2 : sample.check ((3,44),11900) entries=true := by
  apply check_from_cache sample ((3,44),11900) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 59 3 45
private theorem check0_3 : sample.check ((3,45),11966) entries=true := by
  apply check_from_cache sample ((3,45),11966) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 59 3 46
private theorem check0_4 : sample.check ((3,46),11984) entries=true := by
  apply check_from_cache sample ((3,46),11984) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 59 3 47
private theorem check0_5 : sample.check ((3,47),11990) entries=true := by
  apply check_from_cache sample ((3,47),11990) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 59 3 48
private theorem check0_6 : sample.check ((3,48),11946) entries=true := by
  apply check_from_cache sample ((3,48),11946) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 59 3 49
private theorem check0_7 : sample.check ((3,49),11887) entries=true := by
  apply check_from_cache sample ((3,49),11887) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 59 3 50
private theorem check0_8 : sample.check ((3,50),11776) entries=true := by
  apply check_from_cache sample ((3,50),11776) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 59 3 51
private theorem check0_9 : sample.check ((3,51),11647) entries=true := by
  apply check_from_cache sample ((3,51),11647) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 59 4 40
private theorem check0_10 : sample.check ((4,40),11757) entries=true := by
  apply check_from_cache sample ((4,40),11757) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 59 4 41
private theorem check0_11 : sample.check ((4,41),11910) entries=true := by
  apply check_from_cache sample ((4,41),11910) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,42),11704) entries && (sample.check ((3,43),11825) entries && (sample.check ((3,44),11900) entries && (sample.check ((3,45),11966) entries && (sample.check ((3,46),11984) entries && (sample.check ((3,47),11990) entries && (sample.check ((3,48),11946) entries && (sample.check ((3,49),11887) entries && (sample.check ((3,50),11776) entries && (sample.check ((3,51),11647) entries && (sample.check ((4,40),11757) entries && (sample.check ((4,41),11910) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N59
