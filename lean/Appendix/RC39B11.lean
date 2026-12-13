import Appendix.RC39Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N39
open Cert
private theorem check11_0 : sample.check ((13,32),3444) entries=true := by decide +kernel
private theorem check11_1 : sample.check ((13,33),3420) entries=true := by decide +kernel
private theorem check11_2 : sample.check ((13,34),3350) entries=true := by decide +kernel
private theorem check11_3 : sample.check ((13,35),3261) entries=true := by decide +kernel
private theorem check11_4 : sample.check ((14,30),3292) entries=true := by decide +kernel
private theorem check11_5 : sample.check ((14,31),3320) entries=true := by decide +kernel
private theorem check11_6 : sample.check ((14,32),3333) entries=true := by decide +kernel
private theorem check11_7 : sample.check ((14,33),3300) entries=true := by decide +kernel
private theorem check11_8 : sample.check ((14,34),3249) entries=true := by decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,32),3444) entries && (sample.check ((13,33),3420) entries && (sample.check ((13,34),3350) entries && (sample.check ((13,35),3261) entries && (sample.check ((14,30),3292) entries && (sample.check ((14,31),3320) entries && (sample.check ((14,32),3333) entries && (sample.check ((14,33),3300) entries && (sample.check ((14,34),3249) entries && (true))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,Bool.true_and]
end Shortcuts.Appendix.N39
