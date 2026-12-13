import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols0_0 : List Nat := columnHints% 45 2 33
private theorem check0_0 : sample.check ((2,33),5140) entries=true := by
  apply check_from_cache sample ((2,33),5140) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 45 2 34
private theorem check0_1 : sample.check ((2,34),5188) entries=true := by
  apply check_from_cache sample ((2,34),5188) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 45 2 35
private theorem check0_2 : sample.check ((2,35),5200) entries=true := by
  apply check_from_cache sample ((2,35),5200) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 45 2 36
private theorem check0_3 : sample.check ((2,36),5203) entries=true := by
  apply check_from_cache sample ((2,36),5203) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 45 2 37
private theorem check0_4 : sample.check ((2,37),5168) entries=true := by
  apply check_from_cache sample ((2,37),5168) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 45 2 38
private theorem check0_5 : sample.check ((2,38),5121) entries=true := by
  apply check_from_cache sample ((2,38),5121) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 45 3 31
private theorem check0_6 : sample.check ((3,31),5204) entries=true := by
  apply check_from_cache sample ((3,31),5204) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 45 3 32
private theorem check0_7 : sample.check ((3,32),5278) entries=true := by
  apply check_from_cache sample ((3,32),5278) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 45 3 33
private theorem check0_8 : sample.check ((3,33),5347) entries=true := by
  apply check_from_cache sample ((3,33),5347) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 45 3 34
private theorem check0_9 : sample.check ((3,34),5380) entries=true := by
  apply check_from_cache sample ((3,34),5380) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 45 3 35
private theorem check0_10 : sample.check ((3,35),5405) entries=true := by
  apply check_from_cache sample ((3,35),5405) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 45 3 36
private theorem check0_11 : sample.check ((3,36),5392) entries=true := by
  apply check_from_cache sample ((3,36),5392) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,33),5140) entries && (sample.check ((2,34),5188) entries && (sample.check ((2,35),5200) entries && (sample.check ((2,36),5203) entries && (sample.check ((2,37),5168) entries && (sample.check ((2,38),5121) entries && (sample.check ((3,31),5204) entries && (sample.check ((3,32),5278) entries && (sample.check ((3,33),5347) entries && (sample.check ((3,34),5380) entries && (sample.check ((3,35),5405) entries && (sample.check ((3,36),5392) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N45
