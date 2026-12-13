import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private theorem check32_0 : sample.check ((22,45),8404) entries=true := by decide +kernel
private theorem check32_1 : sample.check ((22,46),8368) entries=true := by decide +kernel
private theorem check32_2 : sample.check ((22,47),8264) entries=true := by decide +kernel
theorem block32 : group32.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((22,45),8404) entries && (sample.check ((22,46),8368) entries && (sample.check ((22,47),8264) entries && (true))))=true
  simp only [check32_0,check32_1,check32_2,Bool.true_and]
end Shortcuts.Appendix.N54
