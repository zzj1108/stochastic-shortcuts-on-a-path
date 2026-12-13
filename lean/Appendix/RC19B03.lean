import Appendix.RC19Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
private def cols3_0 : List Nat := columnHints% 19 2 17
private theorem check3_0 : sample.check ((2,17),364) entries=true := by
  apply check_from_cache sample ((2,17),364) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 19 2 18
private theorem check3_1 : sample.check ((2,18),332) entries=true := by
  apply check_from_cache sample ((2,18),332) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 19 3 7
private theorem check3_2 : sample.check ((3,7),160) entries=true := by
  apply check_from_cache sample ((3,7),160) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 19 3 8
private theorem check3_3 : sample.check ((3,8),206) entries=true := by
  apply check_from_cache sample ((3,8),206) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 19 3 9
private theorem check3_4 : sample.check ((3,9),257) entries=true := by
  apply check_from_cache sample ((3,9),257) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 19 3 10
private theorem check3_5 : sample.check ((3,10),296) entries=true := by
  apply check_from_cache sample ((3,10),296) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 19 3 11
private theorem check3_6 : sample.check ((3,11),337) entries=true := by
  apply check_from_cache sample ((3,11),337) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 19 3 12
private theorem check3_7 : sample.check ((3,12),364) entries=true := by
  apply check_from_cache sample ((3,12),364) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 19 3 13
private theorem check3_8 : sample.check ((3,13),390) entries=true := by
  apply check_from_cache sample ((3,13),390) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 19 3 14
private theorem check3_9 : sample.check ((3,14),400) entries=true := by
  apply check_from_cache sample ((3,14),400) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 19 3 15
private theorem check3_10 : sample.check ((3,15),406) entries=true := by
  apply check_from_cache sample ((3,15),406) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 19 3 16
private theorem check3_11 : sample.check ((3,16),394) entries=true := by
  apply check_from_cache sample ((3,16),394) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,17),364) entries && (sample.check ((2,18),332) entries && (sample.check ((3,7),160) entries && (sample.check ((3,8),206) entries && (sample.check ((3,9),257) entries && (sample.check ((3,10),296) entries && (sample.check ((3,11),337) entries && (sample.check ((3,12),364) entries && (sample.check ((3,13),390) entries && (sample.check ((3,14),400) entries && (sample.check ((3,15),406) entries && (sample.check ((3,16),394) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N19
