import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols1_0 : List Nat := columnHints% 30 0 27
private theorem check1_0 : sample.check ((0,27),1274) entries=true := by
  apply check_from_cache sample ((0,27),1274) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 30 0 28
private theorem check1_1 : sample.check ((0,28),1211) entries=true := by
  apply check_from_cache sample ((0,28),1211) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 30 0 29
private theorem check1_2 : sample.check ((0,29),1120) entries=true := by
  apply check_from_cache sample ((0,29),1120) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 30 1 14
private theorem check1_3 : sample.check ((1,14),964) entries=true := by
  apply check_from_cache sample ((1,14),964) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 30 1 15
private theorem check1_4 : sample.check ((1,15),1057) entries=true := by
  apply check_from_cache sample ((1,15),1057) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 30 1 16
private theorem check1_5 : sample.check ((1,16),1134) entries=true := by
  apply check_from_cache sample ((1,16),1134) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 30 1 17
private theorem check1_6 : sample.check ((1,17),1216) entries=true := by
  apply check_from_cache sample ((1,17),1216) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 30 1 18
private theorem check1_7 : sample.check ((1,18),1280) entries=true := by
  apply check_from_cache sample ((1,18),1280) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 30 1 19
private theorem check1_8 : sample.check ((1,19),1346) entries=true := by
  apply check_from_cache sample ((1,19),1346) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 30 1 20
private theorem check1_9 : sample.check ((1,20),1392) entries=true := by
  apply check_from_cache sample ((1,20),1392) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 30 1 21
private theorem check1_10 : sample.check ((1,21),1437) entries=true := by
  apply check_from_cache sample ((1,21),1437) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 30 1 22
private theorem check1_11 : sample.check ((1,22),1460) entries=true := by
  apply check_from_cache sample ((1,22),1460) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,27),1274) entries && (sample.check ((0,28),1211) entries && (sample.check ((0,29),1120) entries && (sample.check ((1,14),964) entries && (sample.check ((1,15),1057) entries && (sample.check ((1,16),1134) entries && (sample.check ((1,17),1216) entries && (sample.check ((1,18),1280) entries && (sample.check ((1,19),1346) entries && (sample.check ((1,20),1392) entries && (sample.check ((1,21),1437) entries && (sample.check ((1,22),1460) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N30
