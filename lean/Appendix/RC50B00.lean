import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols0_0 : List Nat := columnHints% 50 0 38
private theorem check0_0 : sample.check ((0,38),6441) entries=true := by
  apply check_from_cache sample ((0,38),6441) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 50 0 39
private theorem check0_1 : sample.check ((0,39),6460) entries=true := by
  apply check_from_cache sample ((0,39),6460) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 50 0 40
private theorem check0_2 : sample.check ((0,40),6470) entries=true := by
  apply check_from_cache sample ((0,40),6470) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 50 0 41
private theorem check0_3 : sample.check ((0,41),6440) entries=true := by
  apply check_from_cache sample ((0,41),6440) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 50 1 34
private theorem check0_4 : sample.check ((1,34),6464) entries=true := by
  apply check_from_cache sample ((1,34),6464) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 50 1 35
private theorem check0_5 : sample.check ((1,35),6582) entries=true := by
  apply check_from_cache sample ((1,35),6582) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 50 1 36
private theorem check0_6 : sample.check ((1,36),6664) entries=true := by
  apply check_from_cache sample ((1,36),6664) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 50 1 37
private theorem check0_7 : sample.check ((1,37),6741) entries=true := by
  apply check_from_cache sample ((1,37),6741) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 50 1 38
private theorem check0_8 : sample.check ((1,38),6780) entries=true := by
  apply check_from_cache sample ((1,38),6780) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 50 1 39
private theorem check0_9 : sample.check ((1,39),6811) entries=true := by
  apply check_from_cache sample ((1,39),6811) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 50 1 40
private theorem check0_10 : sample.check ((1,40),6802) entries=true := by
  apply check_from_cache sample ((1,40),6802) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 50 1 41
private theorem check0_11 : sample.check ((1,41),6782) entries=true := by
  apply check_from_cache sample ((1,41),6782) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,38),6441) entries && (sample.check ((0,39),6460) entries && (sample.check ((0,40),6470) entries && (sample.check ((0,41),6440) entries && (sample.check ((1,34),6464) entries && (sample.check ((1,35),6582) entries && (sample.check ((1,36),6664) entries && (sample.check ((1,37),6741) entries && (sample.check ((1,38),6780) entries && (sample.check ((1,39),6811) entries && (sample.check ((1,40),6802) entries && (sample.check ((1,41),6782) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N50
