import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private def cols3_0 : List Nat := columnHints% 17 3 7
private theorem check3_0 : sample.check ((3,7),134) entries=true := by
  apply check_from_cache sample ((3,7),134) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 17 3 8
private theorem check3_1 : sample.check ((3,8),170) entries=true := by
  apply check_from_cache sample ((3,8),170) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 17 3 9
private theorem check3_2 : sample.check ((3,9),209) entries=true := by
  apply check_from_cache sample ((3,9),209) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 17 3 10
private theorem check3_3 : sample.check ((3,10),236) entries=true := by
  apply check_from_cache sample ((3,10),236) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 17 3 11
private theorem check3_4 : sample.check ((3,11),263) entries=true := by
  apply check_from_cache sample ((3,11),263) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 17 3 12
private theorem check3_5 : sample.check ((3,12),276) entries=true := by
  apply check_from_cache sample ((3,12),276) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 17 3 13
private theorem check3_6 : sample.check ((3,13),286) entries=true := by
  apply check_from_cache sample ((3,13),286) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 17 3 14
private theorem check3_7 : sample.check ((3,14),280) entries=true := by
  apply check_from_cache sample ((3,14),280) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 17 3 15
private theorem check3_8 : sample.check ((3,15),268) entries=true := by
  apply check_from_cache sample ((3,15),268) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 17 3 16
private theorem check3_9 : sample.check ((3,16),238) entries=true := by
  apply check_from_cache sample ((3,16),238) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 17 4 7
private theorem check3_10 : sample.check ((4,7),100) entries=true := by
  apply check_from_cache sample ((4,7),100) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 17 4 8
private theorem check3_11 : sample.check ((4,8),149) entries=true := by
  apply check_from_cache sample ((4,8),149) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,7),134) entries && (sample.check ((3,8),170) entries && (sample.check ((3,9),209) entries && (sample.check ((3,10),236) entries && (sample.check ((3,11),263) entries && (sample.check ((3,12),276) entries && (sample.check ((3,13),286) entries && (sample.check ((3,14),280) entries && (sample.check ((3,15),268) entries && (sample.check ((3,16),238) entries && (sample.check ((4,7),100) entries && (sample.check ((4,8),149) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N17
