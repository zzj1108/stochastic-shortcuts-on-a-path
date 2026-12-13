import Appendix.RC23Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N23
open Cert
private theorem check11_0 : sample.check ((12,19),416) entries=true := by decide +kernel
private theorem check11_1 : sample.check ((12,20),422) entries=true := by decide +kernel
private theorem check11_2 : sample.check ((12,21),396) entries=true := by decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,19),416) entries && (sample.check ((12,20),422) entries && (sample.check ((12,21),396) entries && (true))))=true
  simp only [check11_0,check11_1,check11_2,Bool.true_and]
end Shortcuts.Appendix.N23
