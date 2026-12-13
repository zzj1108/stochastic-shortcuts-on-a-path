import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private def cols0_0 : List Nat := columnHints% 28 1 19
private theorem check0_0 : sample.check ((1,19),1150) entries=true := by
  apply check_from_cache sample ((1,19),1150) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 28 1 20
private theorem check0_1 : sample.check ((1,20),1176) entries=true := by
  apply check_from_cache sample ((1,20),1176) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 28 1 21
private theorem check0_2 : sample.check ((1,21),1199) entries=true := by
  apply check_from_cache sample ((1,21),1199) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 28 1 22
private theorem check0_3 : sample.check ((1,22),1200) entries=true := by
  apply check_from_cache sample ((1,22),1200) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 28 1 23
private theorem check0_4 : sample.check ((1,23),1195) entries=true := by
  apply check_from_cache sample ((1,23),1195) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 28 1 24
private theorem check0_5 : sample.check ((1,24),1166) entries=true := by
  apply check_from_cache sample ((1,24),1166) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 28 1 25
private theorem check0_6 : sample.check ((1,25),1128) entries=true := by
  apply check_from_cache sample ((1,25),1128) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 28 2 18
private theorem check0_7 : sample.check ((2,18),1178) entries=true := by
  apply check_from_cache sample ((2,18),1178) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 28 2 19
private theorem check0_8 : sample.check ((2,19),1216) entries=true := by
  apply check_from_cache sample ((2,19),1216) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 28 2 20
private theorem check0_9 : sample.check ((2,20),1252) entries=true := by
  apply check_from_cache sample ((2,20),1252) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 28 2 21
private theorem check0_10 : sample.check ((2,21),1266) entries=true := by
  apply check_from_cache sample ((2,21),1266) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 28 2 22
private theorem check0_11 : sample.check ((2,22),1275) entries=true := by
  apply check_from_cache sample ((2,22),1275) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,19),1150) entries && (sample.check ((1,20),1176) entries && (sample.check ((1,21),1199) entries && (sample.check ((1,22),1200) entries && (sample.check ((1,23),1195) entries && (sample.check ((1,24),1166) entries && (sample.check ((1,25),1128) entries && (sample.check ((2,18),1178) entries && (sample.check ((2,19),1216) entries && (sample.check ((2,20),1252) entries && (sample.check ((2,21),1266) entries && (sample.check ((2,22),1275) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N28
