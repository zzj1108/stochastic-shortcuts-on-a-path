import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols10_0 : List Nat := columnHints% 45 11 35
private theorem check10_0 : sample.check ((11,35),5807) entries=true := by
  apply check_from_cache sample ((11,35),5807) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 45 11 36
private theorem check10_1 : sample.check ((11,36),5804) entries=true := by
  apply check_from_cache sample ((11,36),5804) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 45 11 37
private theorem check10_2 : sample.check ((11,37),5786) entries=true := by
  apply check_from_cache sample ((11,37),5786) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 45 11 38
private theorem check10_3 : sample.check ((11,38),5720) entries=true := by
  apply check_from_cache sample ((11,38),5720) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 45 11 39
private theorem check10_4 : sample.check ((11,39),5636) entries=true := by
  apply check_from_cache sample ((11,39),5636) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 45 11 40
private theorem check10_5 : sample.check ((11,40),5502) entries=true := by
  apply check_from_cache sample ((11,40),5502) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 45 11 41
private theorem check10_6 : sample.check ((11,41),5347) entries=true := by
  apply check_from_cache sample ((11,41),5347) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_7 : sample.check ((11,42),5140) entries=true := by decide +kernel
private theorem check10_8 : sample.check ((12,30),5247) entries=true := by decide +kernel
private def cols10_9 : List Nat := columnHints% 45 12 31
private theorem check10_9 : sample.check ((12,31),5388) entries=true := by
  apply check_from_cache sample ((12,31),5388) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 45 12 32
private theorem check10_10 : sample.check ((12,32),5521) entries=true := by
  apply check_from_cache sample ((12,32),5521) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 45 12 33
private theorem check10_11 : sample.check ((12,33),5610) entries=true := by
  apply check_from_cache sample ((12,33),5610) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,35),5807) entries && (sample.check ((11,36),5804) entries && (sample.check ((11,37),5786) entries && (sample.check ((11,38),5720) entries && (sample.check ((11,39),5636) entries && (sample.check ((11,40),5502) entries && (sample.check ((11,41),5347) entries && (sample.check ((11,42),5140) entries && (sample.check ((12,30),5247) entries && (sample.check ((12,31),5388) entries && (sample.check ((12,32),5521) entries && (sample.check ((12,33),5610) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N45
