import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols21_0 : List Nat := columnHints% 54 13 50
private theorem check21_0 : sample.check ((13,50),9156) entries=true := by
  apply check_from_cache sample ((13,50),9156) cols21_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_1 : List Nat := columnHints% 54 13 51
private theorem check21_1 : sample.check ((13,51),8847) entries=true := by
  apply check_from_cache sample ((13,51),8847) cols21_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_2 : List Nat := columnHints% 54 13 52
private theorem check21_2 : sample.check ((13,52),8474) entries=true := by
  apply check_from_cache sample ((13,52),8474) cols21_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_3 : List Nat := columnHints% 54 14 33
private theorem check21_3 : sample.check ((14,33),8430) entries=true := by
  apply check_from_cache sample ((14,33),8430) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 54 14 34
private theorem check21_4 : sample.check ((14,34),8739) entries=true := by
  apply check_from_cache sample ((14,34),8739) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 54 14 35
private theorem check21_5 : sample.check ((14,35),9000) entries=true := by
  apply check_from_cache sample ((14,35),9000) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 54 14 36
private theorem check21_6 : sample.check ((14,36),9255) entries=true := by
  apply check_from_cache sample ((14,36),9255) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 54 14 37
private theorem check21_7 : sample.check ((14,37),9460) entries=true := by
  apply check_from_cache sample ((14,37),9460) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_8 : List Nat := columnHints% 54 14 38
private theorem check21_8 : sample.check ((14,38),9656) entries=true := by
  apply check_from_cache sample ((14,38),9656) cols21_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_9 : List Nat := columnHints% 54 14 39
private theorem check21_9 : sample.check ((14,39),9800) entries=true := by
  apply check_from_cache sample ((14,39),9800) cols21_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_10 : List Nat := columnHints% 54 14 40
private theorem check21_10 : sample.check ((14,40),9932) entries=true := by
  apply check_from_cache sample ((14,40),9932) cols21_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_11 : List Nat := columnHints% 54 14 41
private theorem check21_11 : sample.check ((14,41),10010) entries=true := by
  apply check_from_cache sample ((14,41),10010) cols21_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,50),9156) entries && (sample.check ((13,51),8847) entries && (sample.check ((13,52),8474) entries && (sample.check ((14,33),8430) entries && (sample.check ((14,34),8739) entries && (sample.check ((14,35),9000) entries && (sample.check ((14,36),9255) entries && (sample.check ((14,37),9460) entries && (sample.check ((14,38),9656) entries && (sample.check ((14,39),9800) entries && (sample.check ((14,40),9932) entries && (sample.check ((14,41),10010) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N54
