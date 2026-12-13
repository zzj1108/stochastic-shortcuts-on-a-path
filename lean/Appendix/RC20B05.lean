import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols5_0 : List Nat := columnHints% 20 3 15
private theorem check5_0 : sample.check ((3,15),475) entries=true := by
  apply check_from_cache sample ((3,15),475) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 20 3 16
private theorem check5_1 : sample.check ((3,16),472) entries=true := by
  apply check_from_cache sample ((3,16),472) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 20 3 17
private theorem check5_2 : sample.check ((3,17),463) entries=true := by
  apply check_from_cache sample ((3,17),463) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 20 3 18
private theorem check5_3 : sample.check ((3,18),434) entries=true := by
  apply check_from_cache sample ((3,18),434) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 20 3 19
private theorem check5_4 : sample.check ((3,19),396) entries=true := by
  apply check_from_cache sample ((3,19),396) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 20 4 6
private theorem check5_5 : sample.check ((4,6),70) entries=true := by
  apply check_from_cache sample ((4,6),70) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 20 4 7
private theorem check5_6 : sample.check ((4,7),130) entries=true := by
  apply check_from_cache sample ((4,7),130) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 20 4 8
private theorem check5_7 : sample.check ((4,8),197) entries=true := by
  apply check_from_cache sample ((4,8),197) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 20 4 9
private theorem check5_8 : sample.check ((4,9),252) entries=true := by
  apply check_from_cache sample ((4,9),252) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 20 4 10
private theorem check5_9 : sample.check ((4,10),311) entries=true := by
  apply check_from_cache sample ((4,10),311) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 20 4 11
private theorem check5_10 : sample.check ((4,11),356) entries=true := by
  apply check_from_cache sample ((4,11),356) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 20 4 12
private theorem check5_11 : sample.check ((4,12),402) entries=true := by
  apply check_from_cache sample ((4,12),402) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,15),475) entries && (sample.check ((3,16),472) entries && (sample.check ((3,17),463) entries && (sample.check ((3,18),434) entries && (sample.check ((3,19),396) entries && (sample.check ((4,6),70) entries && (sample.check ((4,7),130) entries && (sample.check ((4,8),197) entries && (sample.check ((4,9),252) entries && (sample.check ((4,10),311) entries && (sample.check ((4,11),356) entries && (sample.check ((4,12),402) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N20
