import Appendix.RC23Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
private theorem check10_0 : sample.check ((10,18),534) entries=true := by decide +kernel
private theorem check10_1 : sample.check ((10,19),540) entries=true := by decide +kernel
private theorem check10_2 : sample.check ((10,20),535) entries=true := by decide +kernel
private theorem check10_3 : sample.check ((10,21),500) entries=true := by decide +kernel
private theorem check10_4 : sample.check ((10,22),451) entries=true := by decide +kernel
private theorem check10_5 : sample.check ((11,17),433) entries=true := by decide +kernel
private theorem check10_6 : sample.check ((11,18),464) entries=true := by decide +kernel
private theorem check10_7 : sample.check ((11,19),485) entries=true := by decide +kernel
private theorem check10_8 : sample.check ((11,20),476) entries=true := by decide +kernel
private theorem check10_9 : sample.check ((11,21),454) entries=true := by decide +kernel
private theorem check10_10 : sample.check ((11,22),400) entries=true := by decide +kernel
private theorem check10_11 : sample.check ((12,18),398) entries=true := by decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,18),534) entries && (sample.check ((10,19),540) entries && (sample.check ((10,20),535) entries && (sample.check ((10,21),500) entries && (sample.check ((10,22),451) entries && (sample.check ((11,17),433) entries && (sample.check ((11,18),464) entries && (sample.check ((11,19),485) entries && (sample.check ((11,20),476) entries && (sample.check ((11,21),454) entries && (sample.check ((11,22),400) entries && (sample.check ((12,18),398) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N23
