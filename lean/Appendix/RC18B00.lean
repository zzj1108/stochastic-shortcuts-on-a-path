import Appendix.RC18Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N18
open Cert
private def cols0_0 : List Nat := columnHints% 18 0 11
private theorem check0_0 : sample.check ((0,11),250) entries=true := by
  apply check_from_cache sample ((0,11),250) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 18 0 12
private theorem check0_1 : sample.check ((0,12),271) entries=true := by
  apply check_from_cache sample ((0,12),271) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 18 0 13
private theorem check0_2 : sample.check ((0,13),280) entries=true := by
  apply check_from_cache sample ((0,13),280) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 18 0 14
private theorem check0_3 : sample.check ((0,14),287) entries=true := by
  apply check_from_cache sample ((0,14),287) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 18 0 15
private theorem check0_4 : sample.check ((0,15),280) entries=true := by
  apply check_from_cache sample ((0,15),280) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 18 0 16
private theorem check0_5 : sample.check ((0,16),268) entries=true := by
  apply check_from_cache sample ((0,16),268) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 18 1 10
private theorem check0_6 : sample.check ((1,10),256) entries=true := by
  apply check_from_cache sample ((1,10),256) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 18 1 11
private theorem check0_7 : sample.check ((1,11),284) entries=true := by
  apply check_from_cache sample ((1,11),284) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 18 1 12
private theorem check0_8 : sample.check ((1,12),300) entries=true := by
  apply check_from_cache sample ((1,12),300) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 18 1 13
private theorem check0_9 : sample.check ((1,13),315) entries=true := by
  apply check_from_cache sample ((1,13),315) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 18 1 14
private theorem check0_10 : sample.check ((1,14),316) entries=true := by
  apply check_from_cache sample ((1,14),316) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 18 1 15
private theorem check0_11 : sample.check ((1,15),313) entries=true := by
  apply check_from_cache sample ((1,15),313) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,11),250) entries && (sample.check ((0,12),271) entries && (sample.check ((0,13),280) entries && (sample.check ((0,14),287) entries && (sample.check ((0,15),280) entries && (sample.check ((0,16),268) entries && (sample.check ((1,10),256) entries && (sample.check ((1,11),284) entries && (sample.check ((1,12),300) entries && (sample.check ((1,13),315) entries && (sample.check ((1,14),316) entries && (sample.check ((1,15),313) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N18
