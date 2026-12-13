import Appendix.RC18Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N18
open Cert
private def cols2_0 : List Nat := columnHints% 18 3 12
private theorem check2_0 : sample.check ((3,12),320) entries=true := by
  apply check_from_cache sample ((3,12),320) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 18 3 13
private theorem check2_1 : sample.check ((3,13),338) entries=true := by
  apply check_from_cache sample ((3,13),338) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 18 3 14
private theorem check2_2 : sample.check ((3,14),340) entries=true := by
  apply check_from_cache sample ((3,14),340) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 18 3 15
private theorem check2_3 : sample.check ((3,15),337) entries=true := by
  apply check_from_cache sample ((3,15),337) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 18 3 16
private theorem check2_4 : sample.check ((3,16),316) entries=true := by
  apply check_from_cache sample ((3,16),316) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 18 3 17
private theorem check2_5 : sample.check ((3,17),287) entries=true := by
  apply check_from_cache sample ((3,17),287) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 18 4 10
private theorem check2_6 : sample.check ((4,10),253) entries=true := by
  apply check_from_cache sample ((4,10),253) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 18 4 11
private theorem check2_7 : sample.check ((4,11),284) entries=true := by
  apply check_from_cache sample ((4,11),284) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 18 4 12
private theorem check2_8 : sample.check ((4,12),314) entries=true := by
  apply check_from_cache sample ((4,12),314) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 18 4 13
private theorem check2_9 : sample.check ((4,13),328) entries=true := by
  apply check_from_cache sample ((4,13),328) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 18 4 14
private theorem check2_10 : sample.check ((4,14),338) entries=true := by
  apply check_from_cache sample ((4,14),338) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 18 4 15
private theorem check2_11 : sample.check ((4,15),330) entries=true := by
  apply check_from_cache sample ((4,15),330) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,12),320) entries && (sample.check ((3,13),338) entries && (sample.check ((3,14),340) entries && (sample.check ((3,15),337) entries && (sample.check ((3,16),316) entries && (sample.check ((3,17),287) entries && (sample.check ((4,10),253) entries && (sample.check ((4,11),284) entries && (sample.check ((4,12),314) entries && (sample.check ((4,13),328) entries && (sample.check ((4,14),338) entries && (sample.check ((4,15),330) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N18
