import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols0_0 : List Nat := columnHints% 48 1 37
private theorem check0_0 : sample.check ((1,37),6023) entries=true := by
  apply check_from_cache sample ((1,37),6023) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 48 1 38
private theorem check0_1 : sample.check ((1,38),6024) entries=true := by
  apply check_from_cache sample ((1,38),6024) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 48 2 33
private theorem check0_2 : sample.check ((2,33),6040) entries=true := by
  apply check_from_cache sample ((2,33),6040) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 48 2 34
private theorem check0_3 : sample.check ((2,34),6142) entries=true := by
  apply check_from_cache sample ((2,34),6142) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 48 2 35
private theorem check0_4 : sample.check ((2,35),6208) entries=true := by
  apply check_from_cache sample ((2,35),6208) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 48 2 36
private theorem check0_5 : sample.check ((2,36),6268) entries=true := by
  apply check_from_cache sample ((2,36),6268) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 48 2 37
private theorem check0_6 : sample.check ((2,37),6290) entries=true := by
  apply check_from_cache sample ((2,37),6290) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 48 2 38
private theorem check0_7 : sample.check ((2,38),6303) entries=true := by
  apply check_from_cache sample ((2,38),6303) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 48 2 39
private theorem check0_8 : sample.check ((2,39),6276) entries=true := by
  apply check_from_cache sample ((2,39),6276) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 48 2 40
private theorem check0_9 : sample.check ((2,40),6237) entries=true := by
  apply check_from_cache sample ((2,40),6237) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 48 2 41
private theorem check0_10 : sample.check ((2,41),6156) entries=true := by
  apply check_from_cache sample ((2,41),6156) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 48 2 42
private theorem check0_11 : sample.check ((2,42),6060) entries=true := by
  apply check_from_cache sample ((2,42),6060) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,37),6023) entries && (sample.check ((1,38),6024) entries && (sample.check ((2,33),6040) entries && (sample.check ((2,34),6142) entries && (sample.check ((2,35),6208) entries && (sample.check ((2,36),6268) entries && (sample.check ((2,37),6290) entries && (sample.check ((2,38),6303) entries && (sample.check ((2,39),6276) entries && (sample.check ((2,40),6237) entries && (sample.check ((2,41),6156) entries && (sample.check ((2,42),6060) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N48
