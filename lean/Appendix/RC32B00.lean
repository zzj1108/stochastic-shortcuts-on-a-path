import Appendix.RC32Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private def cols0_0 : List Nat := columnHints% 32 2 22
private theorem check0_0 : sample.check ((2,22),1827) entries=true := by
  apply check_from_cache sample ((2,22),1827) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 32 2 23
private theorem check0_1 : sample.check ((2,23),1860) entries=true := by
  apply check_from_cache sample ((2,23),1860) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 32 2 24
private theorem check0_2 : sample.check ((2,24),1889) entries=true := by
  apply check_from_cache sample ((2,24),1889) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 32 2 25
private theorem check0_3 : sample.check ((2,25),1892) entries=true := by
  apply check_from_cache sample ((2,25),1892) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 32 2 26
private theorem check0_4 : sample.check ((2,26),1888) entries=true := by
  apply check_from_cache sample ((2,26),1888) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 32 2 27
private theorem check0_5 : sample.check ((2,27),1856) entries=true := by
  apply check_from_cache sample ((2,27),1856) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 32 3 21
private theorem check0_6 : sample.check ((3,21),1848) entries=true := by
  apply check_from_cache sample ((3,21),1848) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 32 3 22
private theorem check0_7 : sample.check ((3,22),1896) entries=true := by
  apply check_from_cache sample ((3,22),1896) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 32 3 23
private theorem check0_8 : sample.check ((3,23),1941) entries=true := by
  apply check_from_cache sample ((3,23),1941) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 32 3 24
private theorem check0_9 : sample.check ((3,24),1960) entries=true := by
  apply check_from_cache sample ((3,24),1960) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 32 3 25
private theorem check0_10 : sample.check ((3,25),1973) entries=true := by
  apply check_from_cache sample ((3,25),1973) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 32 3 26
private theorem check0_11 : sample.check ((3,26),1958) entries=true := by
  apply check_from_cache sample ((3,26),1958) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,22),1827) entries && (sample.check ((2,23),1860) entries && (sample.check ((2,24),1889) entries && (sample.check ((2,25),1892) entries && (sample.check ((2,26),1888) entries && (sample.check ((2,27),1856) entries && (sample.check ((3,21),1848) entries && (sample.check ((3,22),1896) entries && (sample.check ((3,23),1941) entries && (sample.check ((3,24),1960) entries && (sample.check ((3,25),1973) entries && (sample.check ((3,26),1958) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N32
