import Appendix.RC19Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
private def cols8_0 : List Nat := columnHints% 19 8 17
private theorem check8_0 : sample.check ((8,17),284) entries=true := by
  apply check_from_cache sample ((8,17),284) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_1 : sample.check ((8,18),255) entries=true := by decide +kernel
private theorem check8_2 : sample.check ((9,12),140) entries=true := by decide +kernel
private theorem check8_3 : sample.check ((9,13),196) entries=true := by decide +kernel
private theorem check8_4 : sample.check ((9,14),230) entries=true := by decide +kernel
private theorem check8_5 : sample.check ((9,15),257) entries=true := by decide +kernel
private theorem check8_6 : sample.check ((9,16),260) entries=true := by decide +kernel
private theorem check8_7 : sample.check ((9,17),253) entries=true := by decide +kernel
private theorem check8_8 : sample.check ((9,18),220) entries=true := by decide +kernel
private theorem check8_9 : sample.check ((10,14),181) entries=true := by decide +kernel
private theorem check8_10 : sample.check ((10,15),206) entries=true := by decide +kernel
private theorem check8_11 : sample.check ((10,16),222) entries=true := by decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,17),284) entries && (sample.check ((8,18),255) entries && (sample.check ((9,12),140) entries && (sample.check ((9,13),196) entries && (sample.check ((9,14),230) entries && (sample.check ((9,15),257) entries && (sample.check ((9,16),260) entries && (sample.check ((9,17),253) entries && (sample.check ((9,18),220) entries && (sample.check ((10,14),181) entries && (sample.check ((10,15),206) entries && (sample.check ((10,16),222) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N19
