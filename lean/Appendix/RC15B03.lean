import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private def cols3_0 : List Nat := columnHints% 15 3 5
private theorem check3_0 : sample.check ((3,5),40) entries=true := by
  apply check_from_cache sample ((3,5),40) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 15 3 6
private theorem check3_1 : sample.check ((3,6),72) entries=true := by
  apply check_from_cache sample ((3,6),72) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 15 3 7
private theorem check3_2 : sample.check ((3,7),108) entries=true := by
  apply check_from_cache sample ((3,7),108) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 15 3 8
private theorem check3_3 : sample.check ((3,8),134) entries=true := by
  apply check_from_cache sample ((3,8),134) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 15 3 9
private theorem check3_4 : sample.check ((3,9),161) entries=true := by
  apply check_from_cache sample ((3,9),161) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 15 3 10
private theorem check3_5 : sample.check ((3,10),176) entries=true := by
  apply check_from_cache sample ((3,10),176) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 15 3 11
private theorem check3_6 : sample.check ((3,11),189) entries=true := by
  apply check_from_cache sample ((3,11),189) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 15 3 12
private theorem check3_7 : sample.check ((3,12),188) entries=true := by
  apply check_from_cache sample ((3,12),188) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 15 3 13
private theorem check3_8 : sample.check ((3,13),182) entries=true := by
  apply check_from_cache sample ((3,13),182) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 15 3 14
private theorem check3_9 : sample.check ((3,14),160) entries=true := by
  apply check_from_cache sample ((3,14),160) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 15 4 6
private theorem check3_10 : sample.check ((4,6),45) entries=true := by
  apply check_from_cache sample ((4,6),45) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 15 4 7
private theorem check3_11 : sample.check ((4,7),80) entries=true := by
  apply check_from_cache sample ((4,7),80) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,5),40) entries && (sample.check ((3,6),72) entries && (sample.check ((3,7),108) entries && (sample.check ((3,8),134) entries && (sample.check ((3,9),161) entries && (sample.check ((3,10),176) entries && (sample.check ((3,11),189) entries && (sample.check ((3,12),188) entries && (sample.check ((3,13),182) entries && (sample.check ((3,14),160) entries && (sample.check ((4,6),45) entries && (sample.check ((4,7),80) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N15
