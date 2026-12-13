import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private theorem check15_0 : sample.check ((12,31),2328) entries=true := by decide +kernel
private theorem check15_1 : sample.check ((12,32),2241) entries=true := by decide +kernel
private theorem check15_2 : sample.check ((12,33),2110) entries=true := by decide +kernel
private theorem check15_3 : sample.check ((13,24),2060) entries=true := by decide +kernel
private theorem check15_4 : sample.check ((13,25),2170) entries=true := by decide +kernel
private theorem check15_5 : sample.check ((13,26),2242) entries=true := by decide +kernel
private theorem check15_6 : sample.check ((13,27),2303) entries=true := by decide +kernel
private theorem check15_7 : sample.check ((13,28),2324) entries=true := by decide +kernel
private theorem check15_8 : sample.check ((13,29),2331) entries=true := by decide +kernel
private theorem check15_9 : sample.check ((13,30),2296) entries=true := by decide +kernel
private theorem check15_10 : sample.check ((13,31),2244) entries=true := by decide +kernel
private theorem check15_11 : sample.check ((13,32),2148) entries=true := by decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,31),2328) entries && (sample.check ((12,32),2241) entries && (sample.check ((12,33),2110) entries && (sample.check ((13,24),2060) entries && (sample.check ((13,25),2170) entries && (sample.check ((13,26),2242) entries && (sample.check ((13,27),2303) entries && (sample.check ((13,28),2324) entries && (sample.check ((13,29),2331) entries && (sample.check ((13,30),2296) entries && (sample.check ((13,31),2244) entries && (sample.check ((13,32),2148) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N35
