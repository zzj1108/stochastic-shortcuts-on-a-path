import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols3_0 : List Nat := columnHints% 37 3 23
private theorem check3_0 : sample.check ((3,23),2726) entries=true := by
  apply check_from_cache sample ((3,23),2726) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 37 3 24
private theorem check3_1 : sample.check ((3,24),2810) entries=true := by
  apply check_from_cache sample ((3,24),2810) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 37 3 25
private theorem check3_2 : sample.check ((3,25),2893) entries=true := by
  apply check_from_cache sample ((3,25),2893) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 37 3 26
private theorem check3_3 : sample.check ((3,26),2948) entries=true := by
  apply check_from_cache sample ((3,26),2948) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 37 3 27
private theorem check3_4 : sample.check ((3,27),2999) entries=true := by
  apply check_from_cache sample ((3,27),2999) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 37 3 28
private theorem check3_5 : sample.check ((3,28),3020) entries=true := by
  apply check_from_cache sample ((3,28),3020) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 37 3 29
private theorem check3_6 : sample.check ((3,29),3034) entries=true := by
  apply check_from_cache sample ((3,29),3034) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 37 3 30
private theorem check3_7 : sample.check ((3,30),3016) entries=true := by
  apply check_from_cache sample ((3,30),3016) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 37 3 31
private theorem check3_8 : sample.check ((3,31),2988) entries=true := by
  apply check_from_cache sample ((3,31),2988) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 37 3 32
private theorem check3_9 : sample.check ((3,32),2926) entries=true := by
  apply check_from_cache sample ((3,32),2926) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 37 3 33
private theorem check3_10 : sample.check ((3,33),2851) entries=true := by
  apply check_from_cache sample ((3,33),2851) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 37 3 34
private theorem check3_11 : sample.check ((3,34),2740) entries=true := by
  apply check_from_cache sample ((3,34),2740) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,23),2726) entries && (sample.check ((3,24),2810) entries && (sample.check ((3,25),2893) entries && (sample.check ((3,26),2948) entries && (sample.check ((3,27),2999) entries && (sample.check ((3,28),3020) entries && (sample.check ((3,29),3034) entries && (sample.check ((3,30),3016) entries && (sample.check ((3,31),2988) entries && (sample.check ((3,32),2926) entries && (sample.check ((3,33),2851) entries && (sample.check ((3,34),2740) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N37
