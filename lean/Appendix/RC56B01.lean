import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols1_0 : List Nat := columnHints% 56 6 47
private theorem check1_0 : sample.check ((6,47),10880) entries=true := by
  apply check_from_cache sample ((6,47),10880) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check1_1 : sample.check ((6,48),10766) entries=true := by decide +kernel
private def cols1_2 : List Nat := columnHints% 56 7 39
private theorem check1_2 : sample.check ((7,39),10856) entries=true := by
  apply check_from_cache sample ((7,39),10856) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 56 7 40
private theorem check1_3 : sample.check ((7,40),10976) entries=true := by
  apply check_from_cache sample ((7,40),10976) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 56 7 41
private theorem check1_4 : sample.check ((7,41),11088) entries=true := by
  apply check_from_cache sample ((7,41),11088) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 56 7 42
private theorem check1_5 : sample.check ((7,42),11152) entries=true := by
  apply check_from_cache sample ((7,42),11152) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 56 7 43
private theorem check1_6 : sample.check ((7,43),11205) entries=true := by
  apply check_from_cache sample ((7,43),11205) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 56 7 44
private theorem check1_7 : sample.check ((7,44),11208) entries=true := by
  apply check_from_cache sample ((7,44),11208) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 56 7 45
private theorem check1_8 : sample.check ((7,45),11197) entries=true := by
  apply check_from_cache sample ((7,45),11197) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 56 7 46
private theorem check1_9 : sample.check ((7,46),11134) entries=true := by
  apply check_from_cache sample ((7,46),11134) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 56 7 47
private theorem check1_10 : sample.check ((7,47),11054) entries=true := by
  apply check_from_cache sample ((7,47),11054) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 56 7 48
private theorem check1_11 : sample.check ((7,48),10920) entries=true := by
  apply check_from_cache sample ((7,48),10920) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,47),10880) entries && (sample.check ((6,48),10766) entries && (sample.check ((7,39),10856) entries && (sample.check ((7,40),10976) entries && (sample.check ((7,41),11088) entries && (sample.check ((7,42),11152) entries && (sample.check ((7,43),11205) entries && (sample.check ((7,44),11208) entries && (sample.check ((7,45),11197) entries && (sample.check ((7,46),11134) entries && (sample.check ((7,47),11054) entries && (sample.check ((7,48),10920) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N56
