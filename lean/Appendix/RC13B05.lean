import Appendix.RC13Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N13
open Cert
private theorem check5_0 : sample.check ((8,10),27) entries=true := by decide +kernel
private theorem check5_1 : sample.check ((8,11),36) entries=true := by decide +kernel
private theorem check5_2 : sample.check ((8,12),37) entries=true := by decide +kernel
private theorem check5_3 : sample.check ((9,11),20) entries=true := by decide +kernel
private theorem check5_4 : sample.check ((9,12),20) entries=true := by decide +kernel
private theorem check5_5 : sample.check ((10,12),11) entries=true := by decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,10),27) entries && (sample.check ((8,11),36) entries && (sample.check ((8,12),37) entries && (sample.check ((9,11),20) entries && (sample.check ((9,12),20) entries && (sample.check ((10,12),11) entries && (true)))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,Bool.true_and]
end Shortcuts.Appendix.N13
