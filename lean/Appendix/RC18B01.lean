import Appendix.RC18Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N18
open Cert
private def cols1_0 : List Nat := columnHints% 18 1 16
private theorem check1_0 : sample.check ((1,16),294) entries=true := by
  apply check_from_cache sample ((1,16),294) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 18 1 17
private theorem check1_1 : sample.check ((1,17),268) entries=true := by
  apply check_from_cache sample ((1,17),268) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 18 2 10
private theorem check1_2 : sample.check ((2,10),272) entries=true := by
  apply check_from_cache sample ((2,10),272) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 18 2 11
private theorem check1_3 : sample.check ((2,11),296) entries=true := by
  apply check_from_cache sample ((2,11),296) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 18 2 12
private theorem check1_4 : sample.check ((2,12),320) entries=true := by
  apply check_from_cache sample ((2,12),320) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 18 2 13
private theorem check1_5 : sample.check ((2,13),330) entries=true := by
  apply check_from_cache sample ((2,13),330) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 18 2 14
private theorem check1_6 : sample.check ((2,14),337) entries=true := by
  apply check_from_cache sample ((2,14),337) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 18 2 15
private theorem check1_7 : sample.check ((2,15),328) entries=true := by
  apply check_from_cache sample ((2,15),328) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 18 2 16
private theorem check1_8 : sample.check ((2,16),313) entries=true := by
  apply check_from_cache sample ((2,16),313) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 18 2 17
private theorem check1_9 : sample.check ((2,17),280) entries=true := by
  apply check_from_cache sample ((2,17),280) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 18 3 10
private theorem check1_10 : sample.check ((3,10),266) entries=true := by
  apply check_from_cache sample ((3,10),266) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 18 3 11
private theorem check1_11 : sample.check ((3,11),300) entries=true := by
  apply check_from_cache sample ((3,11),300) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,16),294) entries && (sample.check ((1,17),268) entries && (sample.check ((2,10),272) entries && (sample.check ((2,11),296) entries && (sample.check ((2,12),320) entries && (sample.check ((2,13),330) entries && (sample.check ((2,14),337) entries && (sample.check ((2,15),328) entries && (sample.check ((2,16),313) entries && (sample.check ((2,17),280) entries && (sample.check ((3,10),266) entries && (sample.check ((3,11),300) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N18
