import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols3_0 : List Nat := columnHints% 41 3 33
private theorem check3_0 : sample.check ((3,33),4099) entries=true := by
  apply check_from_cache sample ((3,33),4099) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 41 3 34
private theorem check3_1 : sample.check ((3,34),4060) entries=true := by
  apply check_from_cache sample ((3,34),4060) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 41 3 35
private theorem check3_2 : sample.check ((3,35),4009) entries=true := by
  apply check_from_cache sample ((3,35),4009) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 41 3 36
private theorem check3_3 : sample.check ((3,36),3920) entries=true := by
  apply check_from_cache sample ((3,36),3920) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 41 3 37
private theorem check3_4 : sample.check ((3,37),3816) entries=true := by
  apply check_from_cache sample ((3,37),3816) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 41 3 38
private theorem check3_5 : sample.check ((3,38),3672) entries=true := by
  apply check_from_cache sample ((3,38),3672) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 41 3 39
private theorem check3_6 : sample.check ((3,39),3510) entries=true := by
  apply check_from_cache sample ((3,39),3510) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 41 4 24
private theorem check3_7 : sample.check ((4,24),3601) entries=true := by
  apply check_from_cache sample ((4,24),3601) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 41 4 25
private theorem check3_8 : sample.check ((4,25),3730) entries=true := by
  apply check_from_cache sample ((4,25),3730) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 41 4 26
private theorem check3_9 : sample.check ((4,26),3860) entries=true := by
  apply check_from_cache sample ((4,26),3860) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 41 4 27
private theorem check3_10 : sample.check ((4,27),3960) entries=true := by
  apply check_from_cache sample ((4,27),3960) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 41 4 28
private theorem check3_11 : sample.check ((4,28),4058) entries=true := by
  apply check_from_cache sample ((4,28),4058) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,33),4099) entries && (sample.check ((3,34),4060) entries && (sample.check ((3,35),4009) entries && (sample.check ((3,36),3920) entries && (sample.check ((3,37),3816) entries && (sample.check ((3,38),3672) entries && (sample.check ((3,39),3510) entries && (sample.check ((4,24),3601) entries && (sample.check ((4,25),3730) entries && (sample.check ((4,26),3860) entries && (sample.check ((4,27),3960) entries && (sample.check ((4,28),4058) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N41
