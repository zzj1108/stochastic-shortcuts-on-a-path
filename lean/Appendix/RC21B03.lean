import Appendix.RC21Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N21
open Cert
private def cols3_0 : List Nat := columnHints% 21 4 18
private theorem check3_0 : sample.check ((4,18),538) entries=true := by
  apply check_from_cache sample ((4,18),538) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 21 4 19
private theorem check3_1 : sample.check ((4,19),504) entries=true := by
  apply check_from_cache sample ((4,19),504) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 21 4 20
private theorem check3_2 : sample.check ((4,20),460) entries=true := by
  apply check_from_cache sample ((4,20),460) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 21 5 13
private theorem check3_3 : sample.check ((5,13),467) entries=true := by
  apply check_from_cache sample ((5,13),467) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 21 5 14
private theorem check3_4 : sample.check ((5,14),500) entries=true := by
  apply check_from_cache sample ((5,14),500) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 21 5 15
private theorem check3_5 : sample.check ((5,15),530) entries=true := by
  apply check_from_cache sample ((5,15),530) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 21 5 16
private theorem check3_6 : sample.check ((5,16),540) entries=true := by
  apply check_from_cache sample ((5,16),540) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 21 5 17
private theorem check3_7 : sample.check ((5,17),544) entries=true := by
  apply check_from_cache sample ((5,17),544) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 21 5 18
private theorem check3_8 : sample.check ((5,18),526) entries=true := by
  apply check_from_cache sample ((5,18),526) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 21 5 19
private theorem check3_9 : sample.check ((5,19),499) entries=true := by
  apply check_from_cache sample ((5,19),499) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_10 : sample.check ((5,20),448) entries=true := by decide +kernel
private def cols3_11 : List Nat := columnHints% 21 6 14
private theorem check3_11 : sample.check ((6,14),474) entries=true := by
  apply check_from_cache sample ((6,14),474) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,18),538) entries && (sample.check ((4,19),504) entries && (sample.check ((4,20),460) entries && (sample.check ((5,13),467) entries && (sample.check ((5,14),500) entries && (sample.check ((5,15),530) entries && (sample.check ((5,16),540) entries && (sample.check ((5,17),544) entries && (sample.check ((5,18),526) entries && (sample.check ((5,19),499) entries && (sample.check ((5,20),448) entries && (sample.check ((6,14),474) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N21
