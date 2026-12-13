import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols2_0 : List Nat := columnHints% 20 1 10
private theorem check2_0 : sample.check ((1,10),312) entries=true := by
  apply check_from_cache sample ((1,10),312) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 20 1 11
private theorem check2_1 : sample.check ((1,11),352) entries=true := by
  apply check_from_cache sample ((1,11),352) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 20 1 12
private theorem check2_2 : sample.check ((1,12),380) entries=true := by
  apply check_from_cache sample ((1,12),380) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 20 1 13
private theorem check2_3 : sample.check ((1,13),409) entries=true := by
  apply check_from_cache sample ((1,13),409) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 20 1 14
private theorem check2_4 : sample.check ((1,14),424) entries=true := by
  apply check_from_cache sample ((1,14),424) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 20 1 15
private theorem check2_5 : sample.check ((1,15),437) entries=true := by
  apply check_from_cache sample ((1,15),437) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 20 1 16
private theorem check2_6 : sample.check ((1,16),434) entries=true := by
  apply check_from_cache sample ((1,16),434) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 20 1 17
private theorem check2_7 : sample.check ((1,17),426) entries=true := by
  apply check_from_cache sample ((1,17),426) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 20 1 18
private theorem check2_8 : sample.check ((1,18),400) entries=true := by
  apply check_from_cache sample ((1,18),400) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 20 1 19
private theorem check2_9 : sample.check ((1,19),366) entries=true := by
  apply check_from_cache sample ((1,19),366) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 20 2 4
private theorem check2_10 : sample.check ((2,4),48) entries=true := by
  apply check_from_cache sample ((2,4),48) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 20 2 5
private theorem check2_11 : sample.check ((2,5),90) entries=true := by
  apply check_from_cache sample ((2,5),90) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,10),312) entries && (sample.check ((1,11),352) entries && (sample.check ((1,12),380) entries && (sample.check ((1,13),409) entries && (sample.check ((1,14),424) entries && (sample.check ((1,15),437) entries && (sample.check ((1,16),434) entries && (sample.check ((1,17),426) entries && (sample.check ((1,18),400) entries && (sample.check ((1,19),366) entries && (sample.check ((2,4),48) entries && (sample.check ((2,5),90) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N20
