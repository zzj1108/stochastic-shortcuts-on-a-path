import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols3_0 : List Nat := columnHints% 58 4 49
private theorem check3_0 : sample.check ((4,49),11528) entries=true := by
  apply check_from_cache sample ((4,49),11528) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 58 4 50
private theorem check3_1 : sample.check ((4,50),11403) entries=true := by
  apply check_from_cache sample ((4,50),11403) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 58 4 51
private theorem check3_2 : sample.check ((4,51),11224) entries=true := by
  apply check_from_cache sample ((4,51),11224) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 58 4 52
private theorem check3_3 : sample.check ((4,52),11024) entries=true := by
  apply check_from_cache sample ((4,52),11024) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 58 4 53
private theorem check3_4 : sample.check ((4,53),10768) entries=true := by
  apply check_from_cache sample ((4,53),10768) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 58 5 36
private theorem check3_5 : sample.check ((5,36),10750) entries=true := by
  apply check_from_cache sample ((5,36),10750) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 58 5 37
private theorem check3_6 : sample.check ((5,37),10996) entries=true := by
  apply check_from_cache sample ((5,37),10996) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 58 5 38
private theorem check3_7 : sample.check ((5,38),11200) entries=true := by
  apply check_from_cache sample ((5,38),11200) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 58 5 39
private theorem check3_8 : sample.check ((5,39),11402) entries=true := by
  apply check_from_cache sample ((5,39),11402) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 58 5 40
private theorem check3_9 : sample.check ((5,40),11560) entries=true := by
  apply check_from_cache sample ((5,40),11560) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 58 5 41
private theorem check3_10 : sample.check ((5,41),11713) entries=true := by
  apply check_from_cache sample ((5,41),11713) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 58 5 42
private theorem check3_11 : sample.check ((5,42),11820) entries=true := by
  apply check_from_cache sample ((5,42),11820) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,49),11528) entries && (sample.check ((4,50),11403) entries && (sample.check ((4,51),11224) entries && (sample.check ((4,52),11024) entries && (sample.check ((4,53),10768) entries && (sample.check ((5,36),10750) entries && (sample.check ((5,37),10996) entries && (sample.check ((5,38),11200) entries && (sample.check ((5,39),11402) entries && (sample.check ((5,40),11560) entries && (sample.check ((5,41),11713) entries && (sample.check ((5,42),11820) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N58
