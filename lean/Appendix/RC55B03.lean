import Appendix.RC55Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N55
open Cert
private theorem check3_0 : sample.check ((11,46),10744) entries=true := by decide +kernel
private theorem check3_1 : sample.check ((11,47),10636) entries=true := by decide +kernel
private theorem check3_2 : sample.check ((12,40),10647) entries=true := by decide +kernel
private theorem check3_3 : sample.check ((12,41),10738) entries=true := by decide +kernel
private def cols3_4 : List Nat := columnHints% 55 12 42
private theorem check3_4 : sample.check ((12,42),10816) entries=true := by
  apply check_from_cache sample ((12,42),10816) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 55 12 43
private theorem check3_5 : sample.check ((12,43),10840) entries=true := by
  apply check_from_cache sample ((12,43),10840) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 55 12 44
private theorem check3_6 : sample.check ((12,44),10848) entries=true := by
  apply check_from_cache sample ((12,44),10848) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_7 : sample.check ((12,45),10800) entries=true := by decide +kernel
private theorem check3_8 : sample.check ((12,46),10733) entries=true := by decide +kernel
private theorem check3_9 : sample.check ((12,47),10608) entries=true := by decide +kernel
private theorem check3_10 : sample.check ((13,41),10674) entries=true := by decide +kernel
private theorem check3_11 : sample.check ((13,42),10738) entries=true := by decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,46),10744) entries && (sample.check ((11,47),10636) entries && (sample.check ((12,40),10647) entries && (sample.check ((12,41),10738) entries && (sample.check ((12,42),10816) entries && (sample.check ((12,43),10840) entries && (sample.check ((12,44),10848) entries && (sample.check ((12,45),10800) entries && (sample.check ((12,46),10733) entries && (sample.check ((12,47),10608) entries && (sample.check ((13,41),10674) entries && (sample.check ((13,42),10738) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N55
