import Appendix.RC55Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N55
open Cert
private def cols2_0 : List Nat := columnHints% 55 10 43
private theorem check2_0 : sample.check ((10,43),10864) entries=true := by
  apply check_from_cache sample ((10,43),10864) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 55 10 44
private theorem check2_1 : sample.check ((10,44),10865) entries=true := by
  apply check_from_cache sample ((10,44),10865) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 55 10 45
private theorem check2_2 : sample.check ((10,45),10812) entries=true := by
  apply check_from_cache sample ((10,45),10812) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 55 10 46
private theorem check2_3 : sample.check ((10,46),10741) entries=true := by
  apply check_from_cache sample ((10,46),10741) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_4 : sample.check ((10,47),10614) entries=true := by decide +kernel
private theorem check2_5 : sample.check ((11,39),10566) entries=true := by decide +kernel
private theorem check2_6 : sample.check ((11,40),10682) entries=true := by decide +kernel
private theorem check2_7 : sample.check ((11,41),10787) entries=true := by decide +kernel
private def cols2_8 : List Nat := columnHints% 55 11 42
private theorem check2_8 : sample.check ((11,42),10840) entries=true := by
  apply check_from_cache sample ((11,42),10840) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 55 11 43
private theorem check2_9 : sample.check ((11,43),10879) entries=true := by
  apply check_from_cache sample ((11,43),10879) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 55 11 44
private theorem check2_10 : sample.check ((11,44),10864) entries=true := by
  apply check_from_cache sample ((11,44),10864) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 55 11 45
private theorem check2_11 : sample.check ((11,45),10832) entries=true := by
  apply check_from_cache sample ((11,45),10832) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,43),10864) entries && (sample.check ((10,44),10865) entries && (sample.check ((10,45),10812) entries && (sample.check ((10,46),10741) entries && (sample.check ((10,47),10614) entries && (sample.check ((11,39),10566) entries && (sample.check ((11,40),10682) entries && (sample.check ((11,41),10787) entries && (sample.check ((11,42),10840) entries && (sample.check ((11,43),10879) entries && (sample.check ((11,44),10864) entries && (sample.check ((11,45),10832) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N55
