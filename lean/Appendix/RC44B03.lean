import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols3_0 : List Nat := columnHints% 44 2 37
private theorem check3_0 : sample.check ((2,37),4794) entries=true := by
  apply check_from_cache sample ((2,37),4794) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 44 2 38
private theorem check3_1 : sample.check ((2,38),4727) entries=true := by
  apply check_from_cache sample ((2,38),4727) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 44 2 39
private theorem check3_2 : sample.check ((2,39),4620) entries=true := by
  apply check_from_cache sample ((2,39),4620) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 44 2 40
private theorem check3_3 : sample.check ((2,40),4497) entries=true := by
  apply check_from_cache sample ((2,40),4497) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 44 2 41
private theorem check3_4 : sample.check ((2,41),4332) entries=true := by
  apply check_from_cache sample ((2,41),4332) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 44 2 42
private theorem check3_5 : sample.check ((2,42),4148) entries=true := by
  apply check_from_cache sample ((2,42),4148) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 44 3 25
private theorem check3_6 : sample.check ((3,25),4181) entries=true := by
  apply check_from_cache sample ((3,25),4181) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 44 3 26
private theorem check3_7 : sample.check ((3,26),4334) entries=true := by
  apply check_from_cache sample ((3,26),4334) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 44 3 27
private theorem check3_8 : sample.check ((3,27),4490) entries=true := by
  apply check_from_cache sample ((3,27),4490) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 44 3 28
private theorem check3_9 : sample.check ((3,28),4616) entries=true := by
  apply check_from_cache sample ((3,28),4616) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 44 3 29
private theorem check3_10 : sample.check ((3,29),4742) entries=true := by
  apply check_from_cache sample ((3,29),4742) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 44 3 30
private theorem check3_11 : sample.check ((3,30),4836) entries=true := by
  apply check_from_cache sample ((3,30),4836) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,37),4794) entries && (sample.check ((2,38),4727) entries && (sample.check ((2,39),4620) entries && (sample.check ((2,40),4497) entries && (sample.check ((2,41),4332) entries && (sample.check ((2,42),4148) entries && (sample.check ((3,25),4181) entries && (sample.check ((3,26),4334) entries && (sample.check ((3,27),4490) entries && (sample.check ((3,28),4616) entries && (sample.check ((3,29),4742) entries && (sample.check ((3,30),4836) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N44
