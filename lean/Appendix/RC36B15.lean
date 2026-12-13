import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private theorem check15_0 : sample.check ((13,33),2379) entries=true := by decide +kernel
private theorem check15_1 : sample.check ((14,27),2380) entries=true := by decide +kernel
private theorem check15_2 : sample.check ((14,28),2443) entries=true := by decide +kernel
private theorem check15_3 : sample.check ((14,29),2464) entries=true := by decide +kernel
private theorem check15_4 : sample.check ((14,30),2470) entries=true := by decide +kernel
private theorem check15_5 : sample.check ((14,31),2432) entries=true := by decide +kernel
private theorem check15_6 : sample.check ((14,32),2376) entries=true := by decide +kernel
private theorem check15_7 : sample.check ((15,29),2339) entries=true := by decide +kernel
private theorem check15_8 : sample.check ((15,30),2338) entries=true := by decide +kernel
private theorem check15_9 : sample.check ((15,31),2320) entries=true := by decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,33),2379) entries && (sample.check ((14,27),2380) entries && (sample.check ((14,28),2443) entries && (sample.check ((14,29),2464) entries && (sample.check ((14,30),2470) entries && (sample.check ((14,31),2432) entries && (sample.check ((14,32),2376) entries && (sample.check ((15,29),2339) entries && (sample.check ((15,30),2338) entries && (sample.check ((15,31),2320) entries && (true)))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,Bool.true_and]
end Shortcuts.Appendix.N36
