import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private theorem check14_0 : sample.check ((13,23),1090) entries=true := by decide +kernel
private theorem check14_1 : sample.check ((13,24),1100) entries=true := by decide +kernel
private theorem check14_2 : sample.check ((13,25),1096) entries=true := by decide +kernel
private theorem check14_3 : sample.check ((13,26),1054) entries=true := by decide +kernel
private theorem check14_4 : sample.check ((13,27),995) entries=true := by decide +kernel
private theorem check14_5 : sample.check ((14,24),1009) entries=true := by decide +kernel
private theorem check14_6 : sample.check ((14,25),1000) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,23),1090) entries && (sample.check ((13,24),1100) entries && (sample.check ((13,25),1096) entries && (sample.check ((13,26),1054) entries && (sample.check ((13,27),995) entries && (sample.check ((14,24),1009) entries && (sample.check ((14,25),1000) entries && (true))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,Bool.true_and]
end Shortcuts.Appendix.N29
