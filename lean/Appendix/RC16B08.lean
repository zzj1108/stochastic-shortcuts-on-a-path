import Appendix.RC16Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private theorem check8_0 : sample.check ((10,13),66) entries=true := by decide +kernel
private theorem check8_1 : sample.check ((10,14),79) entries=true := by decide +kernel
private theorem check8_2 : sample.check ((10,15),68) entries=true := by decide +kernel
private theorem check8_3 : sample.check ((11,13),36) entries=true := by decide +kernel
private theorem check8_4 : sample.check ((11,14),48) entries=true := by decide +kernel
private theorem check8_5 : sample.check ((11,15),49) entries=true := by decide +kernel
private theorem check8_6 : sample.check ((12,14),26) entries=true := by decide +kernel
private theorem check8_7 : sample.check ((12,15),26) entries=true := by decide +kernel
private theorem check8_8 : sample.check ((13,15),14) entries=true := by decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,13),66) entries && (sample.check ((10,14),79) entries && (sample.check ((10,15),68) entries && (sample.check ((11,13),36) entries && (sample.check ((11,14),48) entries && (sample.check ((11,15),49) entries && (sample.check ((12,14),26) entries && (sample.check ((12,15),26) entries && (sample.check ((13,15),14) entries && (true))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,Bool.true_and]
end Shortcuts.Appendix.N16
