import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols0_0 : List Nat := columnHints% 53 2 38
private theorem check0_0 : sample.check ((2,38),8273) entries=true := by
  apply check_from_cache sample ((2,38),8273) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 53 2 39
private theorem check0_1 : sample.check ((2,39),8346) entries=true := by
  apply check_from_cache sample ((2,39),8346) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 53 2 40
private theorem check0_2 : sample.check ((2,40),8412) entries=true := by
  apply check_from_cache sample ((2,40),8412) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 53 2 41
private theorem check0_3 : sample.check ((2,41),8436) entries=true := by
  apply check_from_cache sample ((2,41),8436) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 53 2 42
private theorem check0_4 : sample.check ((2,42),8450) entries=true := by
  apply check_from_cache sample ((2,42),8450) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 53 2 43
private theorem check0_5 : sample.check ((2,43),8420) entries=true := by
  apply check_from_cache sample ((2,43),8420) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 53 2 44
private theorem check0_6 : sample.check ((2,44),8377) entries=true := by
  apply check_from_cache sample ((2,44),8377) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 53 2 45
private theorem check0_7 : sample.check ((2,45),8288) entries=true := by
  apply check_from_cache sample ((2,45),8288) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 53 2 46
private theorem check0_8 : sample.check ((2,46),8183) entries=true := by
  apply check_from_cache sample ((2,46),8183) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 53 3 35
private theorem check0_9 : sample.check ((3,35),8197) entries=true := by
  apply check_from_cache sample ((3,35),8197) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 53 3 36
private theorem check0_10 : sample.check ((3,36),8336) entries=true := by
  apply check_from_cache sample ((3,36),8336) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 53 3 37
private theorem check0_11 : sample.check ((3,37),8472) entries=true := by
  apply check_from_cache sample ((3,37),8472) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,38),8273) entries && (sample.check ((2,39),8346) entries && (sample.check ((2,40),8412) entries && (sample.check ((2,41),8436) entries && (sample.check ((2,42),8450) entries && (sample.check ((2,43),8420) entries && (sample.check ((2,44),8377) entries && (sample.check ((2,45),8288) entries && (sample.check ((2,46),8183) entries && (sample.check ((3,35),8197) entries && (sample.check ((3,36),8336) entries && (sample.check ((3,37),8472) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N53
