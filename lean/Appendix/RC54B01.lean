import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols1_0 : List Nat := columnHints% 54 2 37
private theorem check1_0 : sample.check ((2,37),8534) entries=true := by
  apply check_from_cache sample ((2,37),8534) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 54 2 38
private theorem check1_1 : sample.check ((2,38),8667) entries=true := by
  apply check_from_cache sample ((2,38),8667) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 54 2 39
private theorem check1_2 : sample.check ((2,39),8760) entries=true := by
  apply check_from_cache sample ((2,39),8760) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 54 2 40
private theorem check1_3 : sample.check ((2,40),8847) entries=true := by
  apply check_from_cache sample ((2,40),8847) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 54 2 41
private theorem check1_4 : sample.check ((2,41),8892) entries=true := by
  apply check_from_cache sample ((2,41),8892) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 54 2 42
private theorem check1_5 : sample.check ((2,42),8928) entries=true := by
  apply check_from_cache sample ((2,42),8928) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 54 2 43
private theorem check1_6 : sample.check ((2,43),8920) entries=true := by
  apply check_from_cache sample ((2,43),8920) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 54 2 44
private theorem check1_7 : sample.check ((2,44),8900) entries=true := by
  apply check_from_cache sample ((2,44),8900) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 54 2 45
private theorem check1_8 : sample.check ((2,45),8834) entries=true := by
  apply check_from_cache sample ((2,45),8834) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 54 2 46
private theorem check1_9 : sample.check ((2,46),8753) entries=true := by
  apply check_from_cache sample ((2,46),8753) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 54 2 47
private theorem check1_10 : sample.check ((2,47),8624) entries=true := by
  apply check_from_cache sample ((2,47),8624) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 54 2 48
private theorem check1_11 : sample.check ((2,48),8477) entries=true := by
  apply check_from_cache sample ((2,48),8477) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,37),8534) entries && (sample.check ((2,38),8667) entries && (sample.check ((2,39),8760) entries && (sample.check ((2,40),8847) entries && (sample.check ((2,41),8892) entries && (sample.check ((2,42),8928) entries && (sample.check ((2,43),8920) entries && (sample.check ((2,44),8900) entries && (sample.check ((2,45),8834) entries && (sample.check ((2,46),8753) entries && (sample.check ((2,47),8624) entries && (sample.check ((2,48),8477) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N54
