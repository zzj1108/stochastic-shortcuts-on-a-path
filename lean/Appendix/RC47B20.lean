import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private theorem check20_0 : sample.check ((16,40),6026) entries=true := by decide +kernel
private theorem check20_1 : sample.check ((16,41),5924) entries=true := by decide +kernel
private theorem check20_2 : sample.check ((16,42),5799) entries=true := by decide +kernel
private theorem check20_3 : sample.check ((16,43),5616) entries=true := by decide +kernel
private theorem check20_4 : sample.check ((17,34),5592) entries=true := by decide +kernel
private theorem check20_5 : sample.check ((17,35),5732) entries=true := by decide +kernel
private theorem check20_6 : sample.check ((17,36),5820) entries=true := by decide +kernel
private theorem check20_7 : sample.check ((17,37),5892) entries=true := by decide +kernel
private theorem check20_8 : sample.check ((17,38),5910) entries=true := by decide +kernel
private theorem check20_9 : sample.check ((17,39),5909) entries=true := by decide +kernel
private theorem check20_10 : sample.check ((17,40),5852) entries=true := by decide +kernel
private theorem check20_11 : sample.check ((17,41),5773) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,40),6026) entries && (sample.check ((16,41),5924) entries && (sample.check ((16,42),5799) entries && (sample.check ((16,43),5616) entries && (sample.check ((17,34),5592) entries && (sample.check ((17,35),5732) entries && (sample.check ((17,36),5820) entries && (sample.check ((17,37),5892) entries && (sample.check ((17,38),5910) entries && (sample.check ((17,39),5909) entries && (sample.check ((17,40),5852) entries && (sample.check ((17,41),5773) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N47
