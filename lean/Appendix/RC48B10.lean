import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols10_0 : List Nat := columnHints% 48 9 41
private theorem check10_0 : sample.check ((9,41),7010) entries=true := by
  apply check_from_cache sample ((9,41),7010) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 48 9 42
private theorem check10_1 : sample.check ((9,42),6880) entries=true := by
  apply check_from_cache sample ((9,42),6880) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 48 9 43
private theorem check10_2 : sample.check ((9,43),6730) entries=true := by
  apply check_from_cache sample ((9,43),6730) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 48 9 44
private theorem check10_3 : sample.check ((9,44),6528) entries=true := by
  apply check_from_cache sample ((9,44),6528) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 48 9 45
private theorem check10_4 : sample.check ((9,45),6303) entries=true := by
  apply check_from_cache sample ((9,45),6303) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 48 9 46
private theorem check10_5 : sample.check ((9,46),6024) entries=true := by
  apply check_from_cache sample ((9,46),6024) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 48 10 29
private theorem check10_6 : sample.check ((10,29),6090) entries=true := by
  apply check_from_cache sample ((10,29),6090) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 48 10 30
private theorem check10_7 : sample.check ((10,30),6315) entries=true := by
  apply check_from_cache sample ((10,30),6315) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 48 10 31
private theorem check10_8 : sample.check ((10,31),6500) entries=true := by
  apply check_from_cache sample ((10,31),6500) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 48 10 32
private theorem check10_9 : sample.check ((10,32),6681) entries=true := by
  apply check_from_cache sample ((10,32),6681) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 48 10 33
private theorem check10_10 : sample.check ((10,33),6820) entries=true := by
  apply check_from_cache sample ((10,33),6820) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 48 10 34
private theorem check10_11 : sample.check ((10,34),6952) entries=true := by
  apply check_from_cache sample ((10,34),6952) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,41),7010) entries && (sample.check ((9,42),6880) entries && (sample.check ((9,43),6730) entries && (sample.check ((9,44),6528) entries && (sample.check ((9,45),6303) entries && (sample.check ((9,46),6024) entries && (sample.check ((10,29),6090) entries && (sample.check ((10,30),6315) entries && (sample.check ((10,31),6500) entries && (sample.check ((10,32),6681) entries && (sample.check ((10,33),6820) entries && (sample.check ((10,34),6952) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N48
