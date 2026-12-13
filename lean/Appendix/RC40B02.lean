import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols2_0 : List Nat := columnHints% 40 1 34
private theorem check2_0 : sample.check ((1,34),3424) entries=true := by
  apply check_from_cache sample ((1,34),3424) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 40 1 35
private theorem check2_1 : sample.check ((1,35),3362) entries=true := by
  apply check_from_cache sample ((1,35),3362) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 40 1 36
private theorem check2_2 : sample.check ((1,36),3264) entries=true := by
  apply check_from_cache sample ((1,36),3264) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 40 1 37
private theorem check2_3 : sample.check ((1,37),3151) entries=true := by
  apply check_from_cache sample ((1,37),3151) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 40 1 38
private theorem check2_4 : sample.check ((1,38),3000) entries=true := by
  apply check_from_cache sample ((1,38),3000) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 40 2 22
private theorem check2_5 : sample.check ((2,22),2931) entries=true := by
  apply check_from_cache sample ((2,22),2931) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 40 2 23
private theorem check2_6 : sample.check ((2,23),3060) entries=true := by
  apply check_from_cache sample ((2,23),3060) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 40 2 24
private theorem check2_7 : sample.check ((2,24),3193) entries=true := by
  apply check_from_cache sample ((2,24),3193) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 40 2 25
private theorem check2_8 : sample.check ((2,25),3300) entries=true := by
  apply check_from_cache sample ((2,25),3300) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 40 2 26
private theorem check2_9 : sample.check ((2,26),3408) entries=true := by
  apply check_from_cache sample ((2,26),3408) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 40 2 27
private theorem check2_10 : sample.check ((2,27),3488) entries=true := by
  apply check_from_cache sample ((2,27),3488) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 40 2 28
private theorem check2_11 : sample.check ((2,28),3566) entries=true := by
  apply check_from_cache sample ((2,28),3566) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,34),3424) entries && (sample.check ((1,35),3362) entries && (sample.check ((1,36),3264) entries && (sample.check ((1,37),3151) entries && (sample.check ((1,38),3000) entries && (sample.check ((2,22),2931) entries && (sample.check ((2,23),3060) entries && (sample.check ((2,24),3193) entries && (sample.check ((2,25),3300) entries && (sample.check ((2,26),3408) entries && (sample.check ((2,27),3488) entries && (sample.check ((2,28),3566) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N40
