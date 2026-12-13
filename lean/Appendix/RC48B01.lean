import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols1_0 : List Nat := columnHints% 48 3 31
private theorem check1_0 : sample.check ((3,31),6035) entries=true := by
  apply check_from_cache sample ((3,31),6035) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 48 3 32
private theorem check1_1 : sample.check ((3,32),6160) entries=true := by
  apply check_from_cache sample ((3,32),6160) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 48 3 33
private theorem check1_2 : sample.check ((3,33),6283) entries=true := by
  apply check_from_cache sample ((3,33),6283) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 48 3 34
private theorem check1_3 : sample.check ((3,34),6370) entries=true := by
  apply check_from_cache sample ((3,34),6370) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 48 3 35
private theorem check1_4 : sample.check ((3,35),6452) entries=true := by
  apply check_from_cache sample ((3,35),6452) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 48 3 36
private theorem check1_5 : sample.check ((3,36),6496) entries=true := by
  apply check_from_cache sample ((3,36),6496) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 48 3 37
private theorem check1_6 : sample.check ((3,37),6532) entries=true := by
  apply check_from_cache sample ((3,37),6532) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 48 3 38
private theorem check1_7 : sample.check ((3,38),6528) entries=true := by
  apply check_from_cache sample ((3,38),6528) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 48 3 39
private theorem check1_8 : sample.check ((3,39),6513) entries=true := by
  apply check_from_cache sample ((3,39),6513) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 48 3 40
private theorem check1_9 : sample.check ((3,40),6456) entries=true := by
  apply check_from_cache sample ((3,40),6456) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 48 3 41
private theorem check1_10 : sample.check ((3,41),6385) entries=true := by
  apply check_from_cache sample ((3,41),6385) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 48 3 42
private theorem check1_11 : sample.check ((3,42),6270) entries=true := by
  apply check_from_cache sample ((3,42),6270) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,31),6035) entries && (sample.check ((3,32),6160) entries && (sample.check ((3,33),6283) entries && (sample.check ((3,34),6370) entries && (sample.check ((3,35),6452) entries && (sample.check ((3,36),6496) entries && (sample.check ((3,37),6532) entries && (sample.check ((3,38),6528) entries && (sample.check ((3,39),6513) entries && (sample.check ((3,40),6456) entries && (sample.check ((3,41),6385) entries && (sample.check ((3,42),6270) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N48
