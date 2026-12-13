import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private theorem check21_0 : sample.check ((17,37),8430) entries=true := by decide +kernel
private theorem check21_1 : sample.check ((17,38),8610) entries=true := by decide +kernel
private theorem check21_2 : sample.check ((17,39),8777) entries=true := by decide +kernel
private def cols21_3 : List Nat := columnHints% 53 17 40
private theorem check21_3 : sample.check ((17,40),8888) entries=true := by
  apply check_from_cache sample ((17,40),8888) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 53 17 41
private theorem check21_4 : sample.check ((17,41),8983) entries=true := by
  apply check_from_cache sample ((17,41),8983) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 53 17 42
private theorem check21_5 : sample.check ((17,42),9020) entries=true := by
  apply check_from_cache sample ((17,42),9020) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 53 17 43
private theorem check21_6 : sample.check ((17,43),9038) entries=true := by
  apply check_from_cache sample ((17,43),9038) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 53 17 44
private theorem check21_7 : sample.check ((17,44),8996) entries=true := by
  apply check_from_cache sample ((17,44),8996) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check21_8 : sample.check ((17,45),8932) entries=true := by decide +kernel
private theorem check21_9 : sample.check ((17,46),8806) entries=true := by decide +kernel
private theorem check21_10 : sample.check ((17,47),8655) entries=true := by decide +kernel
private theorem check21_11 : sample.check ((17,48),8440) entries=true := by decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,37),8430) entries && (sample.check ((17,38),8610) entries && (sample.check ((17,39),8777) entries && (sample.check ((17,40),8888) entries && (sample.check ((17,41),8983) entries && (sample.check ((17,42),9020) entries && (sample.check ((17,43),9038) entries && (sample.check ((17,44),8996) entries && (sample.check ((17,45),8932) entries && (sample.check ((17,46),8806) entries && (sample.check ((17,47),8655) entries && (sample.check ((17,48),8440) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N53
