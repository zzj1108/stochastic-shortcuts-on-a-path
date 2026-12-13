import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols3_0 : List Nat := columnHints% 49 4 37
private theorem check3_0 : sample.check ((4,37),7120) entries=true := by
  apply check_from_cache sample ((4,37),7120) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 49 4 38
private theorem check3_1 : sample.check ((4,38),7151) entries=true := by
  apply check_from_cache sample ((4,38),7151) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 49 4 39
private theorem check3_2 : sample.check ((4,39),7140) entries=true := by
  apply check_from_cache sample ((4,39),7140) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 49 4 40
private theorem check3_3 : sample.check ((4,40),7117) entries=true := by
  apply check_from_cache sample ((4,40),7117) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 49 4 41
private theorem check3_4 : sample.check ((4,41),7050) entries=true := by
  apply check_from_cache sample ((4,41),7050) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 49 4 42
private theorem check3_5 : sample.check ((4,42),6968) entries=true := by
  apply check_from_cache sample ((4,42),6968) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 49 4 43
private theorem check3_6 : sample.check ((4,43),6840) entries=true := by
  apply check_from_cache sample ((4,43),6840) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 49 4 44
private theorem check3_7 : sample.check ((4,44),6694) entries=true := by
  apply check_from_cache sample ((4,44),6694) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 49 4 45
private theorem check3_8 : sample.check ((4,45),6500) entries=true := by
  apply check_from_cache sample ((4,45),6500) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 49 5 30
private theorem check3_9 : sample.check ((5,30),6476) entries=true := by
  apply check_from_cache sample ((5,30),6476) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 49 5 31
private theorem check3_10 : sample.check ((5,31),6662) entries=true := by
  apply check_from_cache sample ((5,31),6662) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 49 5 32
private theorem check3_11 : sample.check ((5,32),6812) entries=true := by
  apply check_from_cache sample ((5,32),6812) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,37),7120) entries && (sample.check ((4,38),7151) entries && (sample.check ((4,39),7140) entries && (sample.check ((4,40),7117) entries && (sample.check ((4,41),7050) entries && (sample.check ((4,42),6968) entries && (sample.check ((4,43),6840) entries && (sample.check ((4,44),6694) entries && (sample.check ((4,45),6500) entries && (sample.check ((5,30),6476) entries && (sample.check ((5,31),6662) entries && (sample.check ((5,32),6812) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N49
