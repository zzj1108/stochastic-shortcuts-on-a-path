import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols17_0 : List Nat := columnHints% 51 14 38
private theorem check17_0 : sample.check ((14,38),8258) entries=true := by
  apply check_from_cache sample ((14,38),8258) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 51 14 39
private theorem check17_1 : sample.check ((14,39),8324) entries=true := by
  apply check_from_cache sample ((14,39),8324) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 51 14 40
private theorem check17_2 : sample.check ((14,40),8375) entries=true := by
  apply check_from_cache sample ((14,40),8375) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 51 14 41
private theorem check17_3 : sample.check ((14,41),8372) entries=true := by
  apply check_from_cache sample ((14,41),8372) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 51 14 42
private theorem check17_4 : sample.check ((14,42),8351) entries=true := by
  apply check_from_cache sample ((14,42),8351) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 51 14 43
private theorem check17_5 : sample.check ((14,43),8274) entries=true := by
  apply check_from_cache sample ((14,43),8274) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 51 14 44
private theorem check17_6 : sample.check ((14,44),8176) entries=true := by
  apply check_from_cache sample ((14,44),8176) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 51 14 45
private theorem check17_7 : sample.check ((14,45),8020) entries=true := by
  apply check_from_cache sample ((14,45),8020) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 51 14 46
private theorem check17_8 : sample.check ((14,46),7840) entries=true := by
  apply check_from_cache sample ((14,46),7840) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_9 : sample.check ((14,47),7600) entries=true := by decide +kernel
private theorem check17_10 : sample.check ((14,48),7333) entries=true := by decide +kernel
private theorem check17_11 : sample.check ((15,34),7440) entries=true := by decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,38),8258) entries && (sample.check ((14,39),8324) entries && (sample.check ((14,40),8375) entries && (sample.check ((14,41),8372) entries && (sample.check ((14,42),8351) entries && (sample.check ((14,43),8274) entries && (sample.check ((14,44),8176) entries && (sample.check ((14,45),8020) entries && (sample.check ((14,46),7840) entries && (sample.check ((14,47),7600) entries && (sample.check ((14,48),7333) entries && (sample.check ((15,34),7440) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N51
