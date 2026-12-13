import Appendix.RC22Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
private def cols3_0 : List Nat := columnHints% 22 4 13
private theorem check3_0 : sample.check ((4,13),536) entries=true := by
  apply check_from_cache sample ((4,13),536) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 22 4 14
private theorem check3_1 : sample.check ((4,14),582) entries=true := by
  apply check_from_cache sample ((4,14),582) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 22 4 15
private theorem check3_2 : sample.check ((4,15),610) entries=true := by
  apply check_from_cache sample ((4,15),610) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 22 4 16
private theorem check3_3 : sample.check ((4,16),635) entries=true := by
  apply check_from_cache sample ((4,16),635) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 22 4 17
private theorem check3_4 : sample.check ((4,17),640) entries=true := by
  apply check_from_cache sample ((4,17),640) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 22 4 18
private theorem check3_5 : sample.check ((4,18),639) entries=true := by
  apply check_from_cache sample ((4,18),639) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 22 4 19
private theorem check3_6 : sample.check ((4,19),616) entries=true := by
  apply check_from_cache sample ((4,19),616) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 22 4 20
private theorem check3_7 : sample.check ((4,20),584) entries=true := by
  apply check_from_cache sample ((4,20),584) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 22 4 21
private theorem check3_8 : sample.check ((4,21),528) entries=true := by
  apply check_from_cache sample ((4,21),528) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 22 5 13
private theorem check3_9 : sample.check ((5,13),518) entries=true := by
  apply check_from_cache sample ((5,13),518) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 22 5 14
private theorem check3_10 : sample.check ((5,14),560) entries=true := by
  apply check_from_cache sample ((5,14),560) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 22 5 15
private theorem check3_11 : sample.check ((5,15),600) entries=true := by
  apply check_from_cache sample ((5,15),600) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,13),536) entries && (sample.check ((4,14),582) entries && (sample.check ((4,15),610) entries && (sample.check ((4,16),635) entries && (sample.check ((4,17),640) entries && (sample.check ((4,18),639) entries && (sample.check ((4,19),616) entries && (sample.check ((4,20),584) entries && (sample.check ((4,21),528) entries && (sample.check ((5,13),518) entries && (sample.check ((5,14),560) entries && (sample.check ((5,15),600) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N22
