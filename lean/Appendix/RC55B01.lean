import Appendix.RC55Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N55
open Cert
private theorem check1_0 : sample.check ((9,40),10660) entries=true := by decide +kernel
private def cols1_1 : List Nat := columnHints% 55 9 41
private theorem check1_1 : sample.check ((9,41),10755) entries=true := by
  apply check_from_cache sample ((9,41),10755) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 55 9 42
private theorem check1_2 : sample.check ((9,42),10800) entries=true := by
  apply check_from_cache sample ((9,42),10800) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 55 9 43
private theorem check1_3 : sample.check ((9,43),10832) entries=true := by
  apply check_from_cache sample ((9,43),10832) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 55 9 44
private theorem check1_4 : sample.check ((9,44),10812) entries=true := by
  apply check_from_cache sample ((9,44),10812) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 55 9 45
private theorem check1_5 : sample.check ((9,45),10776) entries=true := by
  apply check_from_cache sample ((9,45),10776) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check1_6 : sample.check ((9,46),10686) entries=true := by decide +kernel
private theorem check1_7 : sample.check ((9,47),10577) entries=true := by decide +kernel
private theorem check1_8 : sample.check ((10,39),10570) entries=true := by decide +kernel
private theorem check1_9 : sample.check ((10,40),10700) entries=true := by decide +kernel
private def cols1_10 : List Nat := columnHints% 55 10 41
private theorem check1_10 : sample.check ((10,41),10780) entries=true := by
  apply check_from_cache sample ((10,41),10780) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 55 10 42
private theorem check1_11 : sample.check ((10,42),10848) entries=true := by
  apply check_from_cache sample ((10,42),10848) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,40),10660) entries && (sample.check ((9,41),10755) entries && (sample.check ((9,42),10800) entries && (sample.check ((9,43),10832) entries && (sample.check ((9,44),10812) entries && (sample.check ((9,45),10776) entries && (sample.check ((9,46),10686) entries && (sample.check ((9,47),10577) entries && (sample.check ((10,39),10570) entries && (sample.check ((10,40),10700) entries && (sample.check ((10,41),10780) entries && (sample.check ((10,42),10848) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N55
