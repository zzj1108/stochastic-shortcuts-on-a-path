import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private theorem check23_0 : sample.check ((19,39),8278) entries=true := by decide +kernel
private theorem check23_1 : sample.check ((19,40),8410) entries=true := by decide +kernel
private theorem check23_2 : sample.check ((19,41),8525) entries=true := by decide +kernel
private theorem check23_3 : sample.check ((19,42),8580) entries=true := by decide +kernel
private theorem check23_4 : sample.check ((19,43),8615) entries=true := by decide +kernel
private theorem check23_5 : sample.check ((19,44),8588) entries=true := by decide +kernel
private theorem check23_6 : sample.check ((19,45),8538) entries=true := by decide +kernel
private theorem check23_7 : sample.check ((19,46),8424) entries=true := by decide +kernel
private theorem check23_8 : sample.check ((19,47),8284) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((20,41),8250) entries=true := by decide +kernel
private theorem check23_10 : sample.check ((20,42),8336) entries=true := by decide +kernel
private theorem check23_11 : sample.check ((20,43),8360) entries=true := by decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((19,39),8278) entries && (sample.check ((19,40),8410) entries && (sample.check ((19,41),8525) entries && (sample.check ((19,42),8580) entries && (sample.check ((19,43),8615) entries && (sample.check ((19,44),8588) entries && (sample.check ((19,45),8538) entries && (sample.check ((19,46),8424) entries && (sample.check ((19,47),8284) entries && (sample.check ((20,41),8250) entries && (sample.check ((20,42),8336) entries && (sample.check ((20,43),8360) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N53
