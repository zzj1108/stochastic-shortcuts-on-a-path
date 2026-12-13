import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private theorem check8_0 : sample.check ((14,38),8724) entries=true := by decide +kernel
private def cols8_1 : List Nat := columnHints% 52 14 39
private theorem check8_1 : sample.check ((14,39),8816) entries=true := by
  apply check_from_cache sample ((14,39),8816) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 52 14 40
private theorem check8_2 : sample.check ((14,40),8894) entries=true := by
  apply check_from_cache sample ((14,40),8894) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 52 14 41
private theorem check8_3 : sample.check ((14,41),8918) entries=true := by
  apply check_from_cache sample ((14,41),8918) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 52 14 42
private theorem check8_4 : sample.check ((14,42),8925) entries=true := by
  apply check_from_cache sample ((14,42),8925) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_5 : sample.check ((14,43),8876) entries=true := by decide +kernel
private theorem check8_6 : sample.check ((14,44),8807) entries=true := by decide +kernel
private theorem check8_7 : sample.check ((14,45),8680) entries=true := by decide +kernel
private theorem check8_8 : sample.check ((15,39),8678) entries=true := by decide +kernel
private theorem check8_9 : sample.check ((15,40),8744) entries=true := by decide +kernel
private theorem check8_10 : sample.check ((15,41),8794) entries=true := by decide +kernel
private theorem check8_11 : sample.check ((15,42),8788) entries=true := by decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,38),8724) entries && (sample.check ((14,39),8816) entries && (sample.check ((14,40),8894) entries && (sample.check ((14,41),8918) entries && (sample.check ((14,42),8925) entries && (sample.check ((14,43),8876) entries && (sample.check ((14,44),8807) entries && (sample.check ((14,45),8680) entries && (sample.check ((15,39),8678) entries && (sample.check ((15,40),8744) entries && (sample.check ((15,41),8794) entries && (sample.check ((15,42),8788) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N52
