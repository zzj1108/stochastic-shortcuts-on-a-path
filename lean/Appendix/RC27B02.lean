import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private def cols2_0 : List Nat := columnHints% 27 1 26
private theorem check2_0 : sample.check ((1,26),884) entries=true := by
  apply check_from_cache sample ((1,26),884) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 27 2 13
private theorem check2_1 : sample.check ((2,13),780) entries=true := by
  apply check_from_cache sample ((2,13),780) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 27 2 14
private theorem check2_2 : sample.check ((2,14),859) entries=true := by
  apply check_from_cache sample ((2,14),859) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 27 2 15
private theorem check2_3 : sample.check ((2,15),922) entries=true := by
  apply check_from_cache sample ((2,15),922) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 27 2 16
private theorem check2_4 : sample.check ((2,16),988) entries=true := by
  apply check_from_cache sample ((2,16),988) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 27 2 17
private theorem check2_5 : sample.check ((2,17),1036) entries=true := by
  apply check_from_cache sample ((2,17),1036) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 27 2 18
private theorem check2_6 : sample.check ((2,18),1084) entries=true := by
  apply check_from_cache sample ((2,18),1084) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 27 2 19
private theorem check2_7 : sample.check ((2,19),1112) entries=true := by
  apply check_from_cache sample ((2,19),1112) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 27 2 20
private theorem check2_8 : sample.check ((2,20),1137) entries=true := by
  apply check_from_cache sample ((2,20),1137) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 27 2 21
private theorem check2_9 : sample.check ((2,21),1140) entries=true := by
  apply check_from_cache sample ((2,21),1140) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 27 2 22
private theorem check2_10 : sample.check ((2,22),1137) entries=true := by
  apply check_from_cache sample ((2,22),1137) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 27 2 23
private theorem check2_11 : sample.check ((2,23),1110) entries=true := by
  apply check_from_cache sample ((2,23),1110) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,26),884) entries && (sample.check ((2,13),780) entries && (sample.check ((2,14),859) entries && (sample.check ((2,15),922) entries && (sample.check ((2,16),988) entries && (sample.check ((2,17),1036) entries && (sample.check ((2,18),1084) entries && (sample.check ((2,19),1112) entries && (sample.check ((2,20),1137) entries && (sample.check ((2,21),1140) entries && (sample.check ((2,22),1137) entries && (sample.check ((2,23),1110) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N27
