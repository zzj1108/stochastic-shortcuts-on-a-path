import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols3_0 : List Nat := columnHints% 51 4 46
private theorem check3_0 : sample.check ((4,46),7495) entries=true := by
  apply check_from_cache sample ((4,46),7495) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 51 4 47
private theorem check3_1 : sample.check ((4,47),7280) entries=true := by
  apply check_from_cache sample ((4,47),7280) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 51 5 31
private theorem check3_2 : sample.check ((5,31),7250) entries=true := by
  apply check_from_cache sample ((5,31),7250) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 51 5 32
private theorem check3_3 : sample.check ((5,32),7436) entries=true := by
  apply check_from_cache sample ((5,32),7436) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 51 5 33
private theorem check3_4 : sample.check ((5,33),7622) entries=true := by
  apply check_from_cache sample ((5,33),7622) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 51 5 34
private theorem check3_5 : sample.check ((5,34),7770) entries=true := by
  apply check_from_cache sample ((5,34),7770) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 51 5 35
private theorem check3_6 : sample.check ((5,35),7915) entries=true := by
  apply check_from_cache sample ((5,35),7915) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 51 5 36
private theorem check3_7 : sample.check ((5,36),8020) entries=true := by
  apply check_from_cache sample ((5,36),8020) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 51 5 37
private theorem check3_8 : sample.check ((5,37),8119) entries=true := by
  apply check_from_cache sample ((5,37),8119) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 51 5 38
private theorem check3_9 : sample.check ((5,38),8176) entries=true := by
  apply check_from_cache sample ((5,38),8176) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 51 5 39
private theorem check3_10 : sample.check ((5,39),8224) entries=true := by
  apply check_from_cache sample ((5,39),8224) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 51 5 40
private theorem check3_11 : sample.check ((5,40),8228) entries=true := by
  apply check_from_cache sample ((5,40),8228) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,46),7495) entries && (sample.check ((4,47),7280) entries && (sample.check ((5,31),7250) entries && (sample.check ((5,32),7436) entries && (sample.check ((5,33),7622) entries && (sample.check ((5,34),7770) entries && (sample.check ((5,35),7915) entries && (sample.check ((5,36),8020) entries && (sample.check ((5,37),8119) entries && (sample.check ((5,38),8176) entries && (sample.check ((5,39),8224) entries && (sample.check ((5,40),8228) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N51
