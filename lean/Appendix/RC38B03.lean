import Appendix.RC38Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N38
open Cert
private def cols3_0 : List Nat := columnHints% 38 8 29
private theorem check3_0 : sample.check ((8,29),3480) entries=true := by
  apply check_from_cache sample ((8,29),3480) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 38 8 30
private theorem check3_1 : sample.check ((8,30),3497) entries=true := by
  apply check_from_cache sample ((8,30),3497) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 38 8 31
private theorem check3_2 : sample.check ((8,31),3476) entries=true := by
  apply check_from_cache sample ((8,31),3476) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 38 8 32
private theorem check3_3 : sample.check ((8,32),3442) entries=true := by
  apply check_from_cache sample ((8,32),3442) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 38 8 33
private theorem check3_4 : sample.check ((8,33),3368) entries=true := by
  apply check_from_cache sample ((8,33),3368) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_5 : sample.check ((8,34),3278) entries=true := by decide +kernel
private def cols3_6 : List Nat := columnHints% 38 9 27
private theorem check3_6 : sample.check ((9,27),3354) entries=true := by
  apply check_from_cache sample ((9,27),3354) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 38 9 28
private theorem check3_7 : sample.check ((9,28),3408) entries=true := by
  apply check_from_cache sample ((9,28),3408) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 38 9 29
private theorem check3_8 : sample.check ((9,29),3453) entries=true := by
  apply check_from_cache sample ((9,29),3453) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 38 9 30
private theorem check3_9 : sample.check ((9,30),3460) entries=true := by
  apply check_from_cache sample ((9,30),3460) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 38 9 31
private theorem check3_10 : sample.check ((9,31),3455) entries=true := by
  apply check_from_cache sample ((9,31),3455) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 38 9 32
private theorem check3_11 : sample.check ((9,32),3410) entries=true := by
  apply check_from_cache sample ((9,32),3410) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,29),3480) entries && (sample.check ((8,30),3497) entries && (sample.check ((8,31),3476) entries && (sample.check ((8,32),3442) entries && (sample.check ((8,33),3368) entries && (sample.check ((8,34),3278) entries && (sample.check ((9,27),3354) entries && (sample.check ((9,28),3408) entries && (sample.check ((9,29),3453) entries && (sample.check ((9,30),3460) entries && (sample.check ((9,31),3455) entries && (sample.check ((9,32),3410) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N38
