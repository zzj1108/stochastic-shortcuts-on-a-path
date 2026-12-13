import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private theorem check24_0 : sample.check ((20,44),8362) entries=true := by decide +kernel
private theorem check24_1 : sample.check ((20,45),8300) entries=true := by decide +kernel
private theorem check24_2 : sample.check ((20,46),8213) entries=true := by decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((20,44),8362) entries && (sample.check ((20,45),8300) entries && (sample.check ((20,46),8213) entries && (true))))=true
  simp only [check24_0,check24_1,check24_2,Bool.true_and]
end Shortcuts.Appendix.N53
