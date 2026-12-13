import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols5_0 : List Nat := columnHints% 40 3 34
private theorem check5_0 : sample.check ((3,34),3730) entries=true := by
  apply check_from_cache sample ((3,34),3730) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 40 3 35
private theorem check5_1 : sample.check ((3,35),3660) entries=true := by
  apply check_from_cache sample ((3,35),3660) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 40 3 36
private theorem check5_2 : sample.check ((3,36),3552) entries=true := by
  apply check_from_cache sample ((3,36),3552) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 40 3 37
private theorem check5_3 : sample.check ((3,37),3428) entries=true := by
  apply check_from_cache sample ((3,37),3428) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 40 3 38
private theorem check5_4 : sample.check ((3,38),3264) entries=true := by
  apply check_from_cache sample ((3,38),3264) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 40 3 39
private theorem check5_5 : sample.check ((3,39),3081) entries=true := by
  apply check_from_cache sample ((3,39),3081) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 40 4 21
private theorem check5_6 : sample.check ((4,21),2976) entries=true := by
  apply check_from_cache sample ((4,21),2976) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 40 4 22
private theorem check5_7 : sample.check ((4,22),3142) entries=true := by
  apply check_from_cache sample ((4,22),3142) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 40 4 23
private theorem check5_8 : sample.check ((4,23),3282) entries=true := by
  apply check_from_cache sample ((4,23),3282) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 40 4 24
private theorem check5_9 : sample.check ((4,24),3425) entries=true := by
  apply check_from_cache sample ((4,24),3425) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 40 4 25
private theorem check5_10 : sample.check ((4,25),3540) entries=true := by
  apply check_from_cache sample ((4,25),3540) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 40 4 26
private theorem check5_11 : sample.check ((4,26),3655) entries=true := by
  apply check_from_cache sample ((4,26),3655) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,34),3730) entries && (sample.check ((3,35),3660) entries && (sample.check ((3,36),3552) entries && (sample.check ((3,37),3428) entries && (sample.check ((3,38),3264) entries && (sample.check ((3,39),3081) entries && (sample.check ((4,21),2976) entries && (sample.check ((4,22),3142) entries && (sample.check ((4,23),3282) entries && (sample.check ((4,24),3425) entries && (sample.check ((4,25),3540) entries && (sample.check ((4,26),3655) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N40
