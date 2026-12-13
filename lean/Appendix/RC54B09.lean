import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols9_0 : List Nat := columnHints% 54 7 36
private theorem check9_0 : sample.check ((7,36),9492) entries=true := by
  apply check_from_cache sample ((7,36),9492) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 54 7 37
private theorem check9_1 : sample.check ((7,37),9663) entries=true := by
  apply check_from_cache sample ((7,37),9663) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 54 7 38
private theorem check9_2 : sample.check ((7,38),9790) entries=true := by
  apply check_from_cache sample ((7,38),9790) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 54 7 39
private theorem check9_3 : sample.check ((7,39),9910) entries=true := by
  apply check_from_cache sample ((7,39),9910) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 54 7 40
private theorem check9_4 : sample.check ((7,40),9984) entries=true := by
  apply check_from_cache sample ((7,40),9984) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 54 7 41
private theorem check9_5 : sample.check ((7,41),10048) entries=true := by
  apply check_from_cache sample ((7,41),10048) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 54 7 42
private theorem check9_6 : sample.check ((7,42),10064) entries=true := by
  apply check_from_cache sample ((7,42),10064) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 54 7 43
private theorem check9_7 : sample.check ((7,43),10067) entries=true := by
  apply check_from_cache sample ((7,43),10067) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 54 7 44
private theorem check9_8 : sample.check ((7,44),10020) entries=true := by
  apply check_from_cache sample ((7,44),10020) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 54 7 45
private theorem check9_9 : sample.check ((7,45),9957) entries=true := by
  apply check_from_cache sample ((7,45),9957) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 54 7 46
private theorem check9_10 : sample.check ((7,46),9842) entries=true := by
  apply check_from_cache sample ((7,46),9842) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 54 7 47
private theorem check9_11 : sample.check ((7,47),9708) entries=true := by
  apply check_from_cache sample ((7,47),9708) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,36),9492) entries && (sample.check ((7,37),9663) entries && (sample.check ((7,38),9790) entries && (sample.check ((7,39),9910) entries && (sample.check ((7,40),9984) entries && (sample.check ((7,41),10048) entries && (sample.check ((7,42),10064) entries && (sample.check ((7,43),10067) entries && (sample.check ((7,44),10020) entries && (sample.check ((7,45),9957) entries && (sample.check ((7,46),9842) entries && (sample.check ((7,47),9708) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N54
