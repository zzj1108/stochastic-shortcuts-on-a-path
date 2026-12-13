import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols1_0 : List Nat := columnHints% 49 2 40
private theorem check1_0 : sample.check ((2,40),6672) entries=true := by
  apply check_from_cache sample ((2,40),6672) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 49 2 41
private theorem check1_1 : sample.check ((2,41),6612) entries=true := by
  apply check_from_cache sample ((2,41),6612) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 49 2 42
private theorem check1_2 : sample.check ((2,42),6538) entries=true := by
  apply check_from_cache sample ((2,42),6538) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 49 2 43
private theorem check1_3 : sample.check ((2,43),6420) entries=true := by
  apply check_from_cache sample ((2,43),6420) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 49 3 32
private theorem check1_4 : sample.check ((3,32),6454) entries=true := by
  apply check_from_cache sample ((3,32),6454) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 49 3 33
private theorem check1_5 : sample.check ((3,33),6595) entries=true := by
  apply check_from_cache sample ((3,33),6595) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 49 3 34
private theorem check1_6 : sample.check ((3,34),6700) entries=true := by
  apply check_from_cache sample ((3,34),6700) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 49 3 35
private theorem check1_7 : sample.check ((3,35),6801) entries=true := by
  apply check_from_cache sample ((3,35),6801) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 49 3 36
private theorem check1_8 : sample.check ((3,36),6864) entries=true := by
  apply check_from_cache sample ((3,36),6864) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 49 3 37
private theorem check1_9 : sample.check ((3,37),6920) entries=true := by
  apply check_from_cache sample ((3,37),6920) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 49 3 38
private theorem check1_10 : sample.check ((3,38),6936) entries=true := by
  apply check_from_cache sample ((3,38),6936) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 49 3 39
private theorem check1_11 : sample.check ((3,39),6942) entries=true := by
  apply check_from_cache sample ((3,39),6942) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,40),6672) entries && (sample.check ((2,41),6612) entries && (sample.check ((2,42),6538) entries && (sample.check ((2,43),6420) entries && (sample.check ((3,32),6454) entries && (sample.check ((3,33),6595) entries && (sample.check ((3,34),6700) entries && (sample.check ((3,35),6801) entries && (sample.check ((3,36),6864) entries && (sample.check ((3,37),6920) entries && (sample.check ((3,38),6936) entries && (sample.check ((3,39),6942) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N49
