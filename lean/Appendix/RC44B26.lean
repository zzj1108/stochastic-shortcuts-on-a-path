import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private theorem check26_0 : sample.check ((18,38),4395) entries=true := by decide +kernel
private theorem check26_1 : sample.check ((18,39),4300) entries=true := by decide +kernel
private theorem check26_2 : sample.check ((18,40),4181) entries=true := by decide +kernel
private theorem check26_3 : sample.check ((19,34),4130) entries=true := by decide +kernel
private theorem check26_4 : sample.check ((19,35),4212) entries=true := by decide +kernel
private theorem check26_5 : sample.check ((19,36),4240) entries=true := by decide +kernel
private theorem check26_6 : sample.check ((19,37),4248) entries=true := by decide +kernel
private theorem check26_7 : sample.check ((19,38),4200) entries=true := by decide +kernel
private theorem check26_8 : sample.check ((19,39),4129) entries=true := by decide +kernel
theorem block26 : group26.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,38),4395) entries && (sample.check ((18,39),4300) entries && (sample.check ((18,40),4181) entries && (sample.check ((19,34),4130) entries && (sample.check ((19,35),4212) entries && (sample.check ((19,36),4240) entries && (sample.check ((19,37),4248) entries && (sample.check ((19,38),4200) entries && (sample.check ((19,39),4129) entries && (true))))))))))=true
  simp only [check26_0,check26_1,check26_2,check26_3,check26_4,check26_5,check26_6,check26_7,check26_8,Bool.true_and]
end Shortcuts.Appendix.N44
