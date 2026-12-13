import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols4_0 : List Nat := columnHints% 57 6 38
private theorem check4_0 : sample.check ((6,38),10988) entries=true := by
  apply check_from_cache sample ((6,38),10988) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 57 6 39
private theorem check4_1 : sample.check ((6,39),11152) entries=true := by
  apply check_from_cache sample ((6,39),11152) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 57 6 40
private theorem check4_2 : sample.check ((6,40),11311) entries=true := by
  apply check_from_cache sample ((6,40),11311) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 57 6 41
private theorem check4_3 : sample.check ((6,41),11424) entries=true := by
  apply check_from_cache sample ((6,41),11424) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 57 6 42
private theorem check4_4 : sample.check ((6,42),11529) entries=true := by
  apply check_from_cache sample ((6,42),11529) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 57 6 43
private theorem check4_5 : sample.check ((6,43),11586) entries=true := by
  apply check_from_cache sample ((6,43),11586) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 57 6 44
private theorem check4_6 : sample.check ((6,44),11632) entries=true := by
  apply check_from_cache sample ((6,44),11632) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 57 6 45
private theorem check4_7 : sample.check ((6,45),11628) entries=true := by
  apply check_from_cache sample ((6,45),11628) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 57 6 46
private theorem check4_8 : sample.check ((6,46),11610) entries=true := by
  apply check_from_cache sample ((6,46),11610) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 57 6 47
private theorem check4_9 : sample.check ((6,47),11540) entries=true := by
  apply check_from_cache sample ((6,47),11540) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 57 6 48
private theorem check4_10 : sample.check ((6,48),11453) entries=true := by
  apply check_from_cache sample ((6,48),11453) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 57 6 49
private theorem check4_11 : sample.check ((6,49),11312) entries=true := by
  apply check_from_cache sample ((6,49),11312) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,38),10988) entries && (sample.check ((6,39),11152) entries && (sample.check ((6,40),11311) entries && (sample.check ((6,41),11424) entries && (sample.check ((6,42),11529) entries && (sample.check ((6,43),11586) entries && (sample.check ((6,44),11632) entries && (sample.check ((6,45),11628) entries && (sample.check ((6,46),11610) entries && (sample.check ((6,47),11540) entries && (sample.check ((6,48),11453) entries && (sample.check ((6,49),11312) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N57
