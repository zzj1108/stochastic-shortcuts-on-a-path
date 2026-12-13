import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols3_0 : List Nat := columnHints% 40 2 29
private theorem check3_0 : sample.check ((2,29),3614) entries=true := by
  apply check_from_cache sample ((2,29),3614) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 40 2 30
private theorem check3_1 : sample.check ((2,30),3657) entries=true := by
  apply check_from_cache sample ((2,30),3657) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 40 2 31
private theorem check3_2 : sample.check ((2,31),3668) entries=true := by
  apply check_from_cache sample ((2,31),3668) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 40 2 32
private theorem check3_3 : sample.check ((2,32),3671) entries=true := by
  apply check_from_cache sample ((2,32),3671) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 40 2 33
private theorem check3_4 : sample.check ((2,33),3640) entries=true := by
  apply check_from_cache sample ((2,33),3640) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 40 2 34
private theorem check3_5 : sample.check ((2,34),3598) entries=true := by
  apply check_from_cache sample ((2,34),3598) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 40 2 35
private theorem check3_6 : sample.check ((2,35),3520) entries=true := by
  apply check_from_cache sample ((2,35),3520) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 40 2 36
private theorem check3_7 : sample.check ((2,36),3428) entries=true := by
  apply check_from_cache sample ((2,36),3428) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 40 2 37
private theorem check3_8 : sample.check ((2,37),3298) entries=true := by
  apply check_from_cache sample ((2,37),3298) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 40 2 38
private theorem check3_9 : sample.check ((2,38),3151) entries=true := by
  apply check_from_cache sample ((2,38),3151) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 40 2 39
private theorem check3_10 : sample.check ((2,39),2964) entries=true := by
  apply check_from_cache sample ((2,39),2964) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 40 3 21
private theorem check3_11 : sample.check ((3,21),2904) entries=true := by
  apply check_from_cache sample ((3,21),2904) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,29),3614) entries && (sample.check ((2,30),3657) entries && (sample.check ((2,31),3668) entries && (sample.check ((2,32),3671) entries && (sample.check ((2,33),3640) entries && (sample.check ((2,34),3598) entries && (sample.check ((2,35),3520) entries && (sample.check ((2,36),3428) entries && (sample.check ((2,37),3298) entries && (sample.check ((2,38),3151) entries && (sample.check ((2,39),2964) entries && (sample.check ((3,21),2904) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N40
