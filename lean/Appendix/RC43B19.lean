import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private theorem check19_0 : sample.check ((15,39),4277) entries=true := by decide +kernel
private theorem check19_1 : sample.check ((15,40),4100) entries=true := by decide +kernel
private theorem check19_2 : sample.check ((16,31),4144) entries=true := by decide +kernel
private theorem check19_3 : sample.check ((16,32),4268) entries=true := by decide +kernel
private theorem check19_4 : sample.check ((16,33),4344) entries=true := by decide +kernel
private theorem check19_5 : sample.check ((16,34),4405) entries=true := by decide +kernel
private theorem check19_6 : sample.check ((16,35),4416) entries=true := by decide +kernel
private theorem check19_7 : sample.check ((16,36),4409) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((16,37),4350) entries=true := by decide +kernel
private theorem check19_9 : sample.check ((16,38),4270) entries=true := by decide +kernel
private theorem check19_10 : sample.check ((16,39),4136) entries=true := by decide +kernel
private theorem check19_11 : sample.check ((17,33),4163) entries=true := by decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,39),4277) entries && (sample.check ((15,40),4100) entries && (sample.check ((16,31),4144) entries && (sample.check ((16,32),4268) entries && (sample.check ((16,33),4344) entries && (sample.check ((16,34),4405) entries && (sample.check ((16,35),4416) entries && (sample.check ((16,36),4409) entries && (sample.check ((16,37),4350) entries && (sample.check ((16,38),4270) entries && (sample.check ((16,39),4136) entries && (sample.check ((17,33),4163) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N43
