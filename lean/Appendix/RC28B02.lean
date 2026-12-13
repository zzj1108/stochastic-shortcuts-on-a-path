import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private def cols2_0 : List Nat := columnHints% 28 3 25
private theorem check2_0 : sample.check ((3,25),1237) entries=true := by
  apply check_from_cache sample ((3,25),1237) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 28 3 26
private theorem check2_1 : sample.check ((3,26),1166) entries=true := by
  apply check_from_cache sample ((3,26),1166) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 28 4 17
private theorem check2_2 : sample.check ((4,17),1180) entries=true := by
  apply check_from_cache sample ((4,17),1180) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 28 4 18
private theorem check2_3 : sample.check ((4,18),1245) entries=true := by
  apply check_from_cache sample ((4,18),1245) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 28 4 19
private theorem check2_4 : sample.check ((4,19),1288) entries=true := by
  apply check_from_cache sample ((4,19),1288) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 28 4 20
private theorem check2_5 : sample.check ((4,20),1328) entries=true := by
  apply check_from_cache sample ((4,20),1328) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 28 4 21
private theorem check2_6 : sample.check ((4,21),1344) entries=true := by
  apply check_from_cache sample ((4,21),1344) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 28 4 22
private theorem check2_7 : sample.check ((4,22),1354) entries=true := by
  apply check_from_cache sample ((4,22),1354) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 28 4 23
private theorem check2_8 : sample.check ((4,23),1338) entries=true := by
  apply check_from_cache sample ((4,23),1338) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 28 4 24
private theorem check2_9 : sample.check ((4,24),1313) entries=true := by
  apply check_from_cache sample ((4,24),1313) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 28 4 25
private theorem check2_10 : sample.check ((4,25),1260) entries=true := by
  apply check_from_cache sample ((4,25),1260) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 28 4 26
private theorem check2_11 : sample.check ((4,26),1195) entries=true := by
  apply check_from_cache sample ((4,26),1195) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,25),1237) entries && (sample.check ((3,26),1166) entries && (sample.check ((4,17),1180) entries && (sample.check ((4,18),1245) entries && (sample.check ((4,19),1288) entries && (sample.check ((4,20),1328) entries && (sample.check ((4,21),1344) entries && (sample.check ((4,22),1354) entries && (sample.check ((4,23),1338) entries && (sample.check ((4,24),1313) entries && (sample.check ((4,25),1260) entries && (sample.check ((4,26),1195) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N28
