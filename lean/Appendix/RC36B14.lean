import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private theorem check14_0 : sample.check ((12,31),2634) entries=true := by decide +kernel
private theorem check14_1 : sample.check ((12,32),2569) entries=true := by decide +kernel
private theorem check14_2 : sample.check ((12,33),2460) entries=true := by decide +kernel
private theorem check14_3 : sample.check ((12,34),2331) entries=true := by decide +kernel
private theorem check14_4 : sample.check ((13,25),2349) entries=true := by decide +kernel
private theorem check14_5 : sample.check ((13,26),2440) entries=true := by decide +kernel
private theorem check14_6 : sample.check ((13,27),2521) entries=true := by decide +kernel
private theorem check14_7 : sample.check ((13,28),2562) entries=true := by decide +kernel
private theorem check14_8 : sample.check ((13,29),2590) entries=true := by decide +kernel
private theorem check14_9 : sample.check ((13,30),2576) entries=true := by decide +kernel
private theorem check14_10 : sample.check ((13,31),2546) entries=true := by decide +kernel
private theorem check14_11 : sample.check ((13,32),2472) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,31),2634) entries && (sample.check ((12,32),2569) entries && (sample.check ((12,33),2460) entries && (sample.check ((12,34),2331) entries && (sample.check ((13,25),2349) entries && (sample.check ((13,26),2440) entries && (sample.check ((13,27),2521) entries && (sample.check ((13,28),2562) entries && (sample.check ((13,29),2590) entries && (sample.check ((13,30),2576) entries && (sample.check ((13,31),2546) entries && (sample.check ((13,32),2472) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N36
