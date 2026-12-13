import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols3_0 : List Nat := columnHints% 45 5 38
private theorem check3_0 : sample.check ((5,38),5584) entries=true := by
  apply check_from_cache sample ((5,38),5584) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 45 5 39
private theorem check3_1 : sample.check ((5,39),5500) entries=true := by
  apply check_from_cache sample ((5,39),5500) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 45 5 40
private theorem check3_2 : sample.check ((5,40),5372) entries=true := by
  apply check_from_cache sample ((5,40),5372) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 45 5 41
private theorem check3_3 : sample.check ((5,41),5226) entries=true := by
  apply check_from_cache sample ((5,41),5226) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 45 6 28
private theorem check3_4 : sample.check ((6,28),5184) entries=true := by
  apply check_from_cache sample ((6,28),5184) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 45 6 29
private theorem check3_5 : sample.check ((6,29),5324) entries=true := by
  apply check_from_cache sample ((6,29),5324) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 45 6 30
private theorem check3_6 : sample.check ((6,30),5462) entries=true := by
  apply check_from_cache sample ((6,30),5462) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 45 6 31
private theorem check3_7 : sample.check ((6,31),5564) entries=true := by
  apply check_from_cache sample ((6,31),5564) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 45 6 32
private theorem check3_8 : sample.check ((6,32),5661) entries=true := by
  apply check_from_cache sample ((6,32),5661) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 45 6 33
private theorem check3_9 : sample.check ((6,33),5720) entries=true := by
  apply check_from_cache sample ((6,33),5720) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 45 6 34
private theorem check3_10 : sample.check ((6,34),5771) entries=true := by
  apply check_from_cache sample ((6,34),5771) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 45 6 35
private theorem check3_11 : sample.check ((6,35),5782) entries=true := by
  apply check_from_cache sample ((6,35),5782) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,38),5584) entries && (sample.check ((5,39),5500) entries && (sample.check ((5,40),5372) entries && (sample.check ((5,41),5226) entries && (sample.check ((6,28),5184) entries && (sample.check ((6,29),5324) entries && (sample.check ((6,30),5462) entries && (sample.check ((6,31),5564) entries && (sample.check ((6,32),5661) entries && (sample.check ((6,33),5720) entries && (sample.check ((6,34),5771) entries && (sample.check ((6,35),5782) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N45
