import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols0_0 : List Nat := columnHints% 51 2 36
private theorem check0_0 : sample.check ((2,36),7333) entries=true := by
  apply check_from_cache sample ((2,36),7333) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 51 2 37
private theorem check0_1 : sample.check ((2,37),7412) entries=true := by
  apply check_from_cache sample ((2,37),7412) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 51 2 38
private theorem check0_2 : sample.check ((2,38),7485) entries=true := by
  apply check_from_cache sample ((2,38),7485) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 51 2 39
private theorem check0_3 : sample.check ((2,39),7518) entries=true := by
  apply check_from_cache sample ((2,39),7518) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 51 2 40
private theorem check0_4 : sample.check ((2,40),7542) entries=true := by
  apply check_from_cache sample ((2,40),7542) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 51 2 41
private theorem check0_5 : sample.check ((2,41),7524) entries=true := by
  apply check_from_cache sample ((2,41),7524) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 51 2 42
private theorem check0_6 : sample.check ((2,42),7494) entries=true := by
  apply check_from_cache sample ((2,42),7494) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 51 2 43
private theorem check0_7 : sample.check ((2,43),7420) entries=true := by
  apply check_from_cache sample ((2,43),7420) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 51 2 44
private theorem check0_8 : sample.check ((2,44),7331) entries=true := by
  apply check_from_cache sample ((2,44),7331) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 51 3 34
private theorem check0_9 : sample.check ((3,34),7360) entries=true := by
  apply check_from_cache sample ((3,34),7360) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 51 3 35
private theorem check0_10 : sample.check ((3,35),7499) entries=true := by
  apply check_from_cache sample ((3,35),7499) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 51 3 36
private theorem check0_11 : sample.check ((3,36),7600) entries=true := by
  apply check_from_cache sample ((3,36),7600) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,36),7333) entries && (sample.check ((2,37),7412) entries && (sample.check ((2,38),7485) entries && (sample.check ((2,39),7518) entries && (sample.check ((2,40),7542) entries && (sample.check ((2,41),7524) entries && (sample.check ((2,42),7494) entries && (sample.check ((2,43),7420) entries && (sample.check ((2,44),7331) entries && (sample.check ((3,34),7360) entries && (sample.check ((3,35),7499) entries && (sample.check ((3,36),7600) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N51
