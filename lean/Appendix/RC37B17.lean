import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private theorem check17_0 : sample.check ((14,32),2695) entries=true := by decide +kernel
private theorem check17_1 : sample.check ((14,33),2616) entries=true := by decide +kernel
private theorem check17_2 : sample.check ((14,34),2517) entries=true := by decide +kernel
private theorem check17_3 : sample.check ((15,28),2518) entries=true := by decide +kernel
private theorem check17_4 : sample.check ((15,29),2583) entries=true := by decide +kernel
private theorem check17_5 : sample.check ((15,30),2604) entries=true := by decide +kernel
private theorem check17_6 : sample.check ((15,31),2609) entries=true := by decide +kernel
private theorem check17_7 : sample.check ((15,32),2568) entries=true := by decide +kernel
private theorem check17_8 : sample.check ((15,33),2508) entries=true := by decide +kernel
private theorem check17_9 : sample.check ((16,30),2466) entries=true := by decide +kernel
private theorem check17_10 : sample.check ((16,31),2464) entries=true := by decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,32),2695) entries && (sample.check ((14,33),2616) entries && (sample.check ((14,34),2517) entries && (sample.check ((15,28),2518) entries && (sample.check ((15,29),2583) entries && (sample.check ((15,30),2604) entries && (sample.check ((15,31),2609) entries && (sample.check ((15,32),2568) entries && (sample.check ((15,33),2508) entries && (sample.check ((16,30),2466) entries && (sample.check ((16,31),2464) entries && (true))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,Bool.true_and]
end Shortcuts.Appendix.N37
