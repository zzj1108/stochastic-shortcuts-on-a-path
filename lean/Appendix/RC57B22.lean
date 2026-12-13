import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private theorem check22_0 : sample.check ((17,50),11152) entries=true := by decide +kernel
private theorem check22_1 : sample.check ((17,51),10948) entries=true := by decide +kernel
private theorem check22_2 : sample.check ((17,52),10676) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((18,39),10410) entries=true := by decide +kernel
private theorem check22_4 : sample.check ((18,40),10668) entries=true := by decide +kernel
private theorem check22_5 : sample.check ((18,41),10868) entries=true := by decide +kernel
private theorem check22_6 : sample.check ((18,42),11054) entries=true := by decide +kernel
private def cols22_7 : List Nat := columnHints% 57 18 43
private theorem check22_7 : sample.check ((18,43),11180) entries=true := by
  apply check_from_cache sample ((18,43),11180) cols22_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_8 : List Nat := columnHints% 57 18 44
private theorem check22_8 : sample.check ((18,44),11289) entries=true := by
  apply check_from_cache sample ((18,44),11289) cols22_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_9 : List Nat := columnHints% 57 18 45
private theorem check22_9 : sample.check ((18,45),11336) entries=true := by
  apply check_from_cache sample ((18,45),11336) cols22_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_10 : List Nat := columnHints% 57 18 46
private theorem check22_10 : sample.check ((18,46),11363) entries=true := by
  apply check_from_cache sample ((18,46),11363) cols22_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_11 : List Nat := columnHints% 57 18 47
private theorem check22_11 : sample.check ((18,47),11326) entries=true := by
  apply check_from_cache sample ((18,47),11326) cols22_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,50),11152) entries && (sample.check ((17,51),10948) entries && (sample.check ((17,52),10676) entries && (sample.check ((18,39),10410) entries && (sample.check ((18,40),10668) entries && (sample.check ((18,41),10868) entries && (sample.check ((18,42),11054) entries && (sample.check ((18,43),11180) entries && (sample.check ((18,44),11289) entries && (sample.check ((18,45),11336) entries && (sample.check ((18,46),11363) entries && (sample.check ((18,47),11326) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N57
