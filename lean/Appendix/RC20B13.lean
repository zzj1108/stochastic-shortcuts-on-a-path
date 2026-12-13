import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private theorem check13_0 : sample.check ((13,16),112) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((13,17),143) entries=true := by decide +kernel
private theorem check13_2 : sample.check ((13,18),144) entries=true := by decide +kernel
private theorem check13_3 : sample.check ((13,19),131) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((14,16),60) entries=true := by decide +kernel
private theorem check13_5 : sample.check ((14,17),90) entries=true := by decide +kernel
private theorem check13_6 : sample.check ((14,18),107) entries=true := by decide +kernel
private theorem check13_7 : sample.check ((14,19),92) entries=true := by decide +kernel
private theorem check13_8 : sample.check ((15,17),48) entries=true := by decide +kernel
private theorem check13_9 : sample.check ((15,18),64) entries=true := by decide +kernel
private theorem check13_10 : sample.check ((15,19),65) entries=true := by decide +kernel
private theorem check13_11 : sample.check ((16,18),34) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,16),112) entries && (sample.check ((13,17),143) entries && (sample.check ((13,18),144) entries && (sample.check ((13,19),131) entries && (sample.check ((14,16),60) entries && (sample.check ((14,17),90) entries && (sample.check ((14,18),107) entries && (sample.check ((14,19),92) entries && (sample.check ((15,17),48) entries && (sample.check ((15,18),64) entries && (sample.check ((15,19),65) entries && (sample.check ((16,18),34) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N20
