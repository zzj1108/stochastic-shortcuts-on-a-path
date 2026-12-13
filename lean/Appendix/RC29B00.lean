import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private def cols0_0 : List Nat := columnHints% 29 0 17
private theorem check0_0 : sample.check ((0,17),1032) entries=true := by
  apply check_from_cache sample ((0,17),1032) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 29 0 18
private theorem check0_1 : sample.check ((0,18),1095) entries=true := by
  apply check_from_cache sample ((0,18),1095) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 29 0 19
private theorem check0_2 : sample.check ((0,19),1140) entries=true := by
  apply check_from_cache sample ((0,19),1140) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 29 0 20
private theorem check0_3 : sample.check ((0,20),1185) entries=true := by
  apply check_from_cache sample ((0,20),1185) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 29 0 21
private theorem check0_4 : sample.check ((0,21),1210) entries=true := by
  apply check_from_cache sample ((0,21),1210) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 29 0 22
private theorem check0_5 : sample.check ((0,22),1232) entries=true := by
  apply check_from_cache sample ((0,22),1232) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 29 0 23
private theorem check0_6 : sample.check ((0,23),1232) entries=true := by
  apply check_from_cache sample ((0,23),1232) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 29 0 24
private theorem check0_7 : sample.check ((0,24),1226) entries=true := by
  apply check_from_cache sample ((0,24),1226) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 29 0 25
private theorem check0_8 : sample.check ((0,25),1196) entries=true := by
  apply check_from_cache sample ((0,25),1196) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 29 0 26
private theorem check0_9 : sample.check ((0,26),1157) entries=true := by
  apply check_from_cache sample ((0,26),1157) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 29 0 27
private theorem check0_10 : sample.check ((0,27),1092) entries=true := by
  apply check_from_cache sample ((0,27),1092) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 29 0 28
private theorem check0_11 : sample.check ((0,28),1015) entries=true := by
  apply check_from_cache sample ((0,28),1015) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,17),1032) entries && (sample.check ((0,18),1095) entries && (sample.check ((0,19),1140) entries && (sample.check ((0,20),1185) entries && (sample.check ((0,21),1210) entries && (sample.check ((0,22),1232) entries && (sample.check ((0,23),1232) entries && (sample.check ((0,24),1226) entries && (sample.check ((0,25),1196) entries && (sample.check ((0,26),1157) entries && (sample.check ((0,27),1092) entries && (sample.check ((0,28),1015) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N29
