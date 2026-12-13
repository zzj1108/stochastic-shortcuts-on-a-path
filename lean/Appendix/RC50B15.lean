import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols15_0 : List Nat := columnHints% 50 10 40
private theorem check15_0 : sample.check ((10,40),8125) entries=true := by
  apply check_from_cache sample ((10,40),8125) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 50 10 41
private theorem check15_1 : sample.check ((10,41),8080) entries=true := by
  apply check_from_cache sample ((10,41),8080) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 50 10 42
private theorem check15_2 : sample.check ((10,42),8018) entries=true := by
  apply check_from_cache sample ((10,42),8018) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 50 10 43
private theorem check15_3 : sample.check ((10,43),7904) entries=true := by
  apply check_from_cache sample ((10,43),7904) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 50 10 44
private theorem check15_4 : sample.check ((10,44),7770) entries=true := by
  apply check_from_cache sample ((10,44),7770) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 50 10 45
private theorem check15_5 : sample.check ((10,45),7582) entries=true := by
  apply check_from_cache sample ((10,45),7582) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 50 10 46
private theorem check15_6 : sample.check ((10,46),7371) entries=true := by
  apply check_from_cache sample ((10,46),7371) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 50 10 47
private theorem check15_7 : sample.check ((10,47),7104) entries=true := by
  apply check_from_cache sample ((10,47),7104) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 50 10 48
private theorem check15_8 : sample.check ((10,48),6811) entries=true := by
  apply check_from_cache sample ((10,48),6811) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 50 10 49
private theorem check15_9 : sample.check ((10,49),6460) entries=true := by
  apply check_from_cache sample ((10,49),6460) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 50 11 29
private theorem check15_10 : sample.check ((11,29),6536) entries=true := by
  apply check_from_cache sample ((11,29),6536) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 50 11 30
private theorem check15_11 : sample.check ((11,30),6792) entries=true := by
  apply check_from_cache sample ((11,30),6792) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,40),8125) entries && (sample.check ((10,41),8080) entries && (sample.check ((10,42),8018) entries && (sample.check ((10,43),7904) entries && (sample.check ((10,44),7770) entries && (sample.check ((10,45),7582) entries && (sample.check ((10,46),7371) entries && (sample.check ((10,47),7104) entries && (sample.check ((10,48),6811) entries && (sample.check ((10,49),6460) entries && (sample.check ((11,29),6536) entries && (sample.check ((11,30),6792) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N50
