import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols3_0 : List Nat := columnHints% 56 8 49
private theorem check3_0 : sample.check ((8,49),10880) entries=true := by
  apply check_from_cache sample ((8,49),10880) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 56 9 38
private theorem check3_1 : sample.check ((9,38),10864) entries=true := by
  apply check_from_cache sample ((9,38),10864) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 56 9 39
private theorem check3_2 : sample.check ((9,39),11041) entries=true := by
  apply check_from_cache sample ((9,39),11041) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 56 9 40
private theorem check3_3 : sample.check ((9,40),11170) entries=true := by
  apply check_from_cache sample ((9,40),11170) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 56 9 41
private theorem check3_4 : sample.check ((9,41),11290) entries=true := by
  apply check_from_cache sample ((9,41),11290) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 56 9 42
private theorem check3_5 : sample.check ((9,42),11360) entries=true := by
  apply check_from_cache sample ((9,42),11360) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 56 9 43
private theorem check3_6 : sample.check ((9,43),11418) entries=true := by
  apply check_from_cache sample ((9,43),11418) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 56 9 44
private theorem check3_7 : sample.check ((9,44),11424) entries=true := by
  apply check_from_cache sample ((9,44),11424) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 56 9 45
private theorem check3_8 : sample.check ((9,45),11415) entries=true := by
  apply check_from_cache sample ((9,45),11415) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 56 9 46
private theorem check3_9 : sample.check ((9,46),11352) entries=true := by
  apply check_from_cache sample ((9,46),11352) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 56 9 47
private theorem check3_10 : sample.check ((9,47),11271) entries=true := by
  apply check_from_cache sample ((9,47),11271) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 56 9 48
private theorem check3_11 : sample.check ((9,48),11134) entries=true := by
  apply check_from_cache sample ((9,48),11134) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,49),10880) entries && (sample.check ((9,38),10864) entries && (sample.check ((9,39),11041) entries && (sample.check ((9,40),11170) entries && (sample.check ((9,41),11290) entries && (sample.check ((9,42),11360) entries && (sample.check ((9,43),11418) entries && (sample.check ((9,44),11424) entries && (sample.check ((9,45),11415) entries && (sample.check ((9,46),11352) entries && (sample.check ((9,47),11271) entries && (sample.check ((9,48),11134) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N56
