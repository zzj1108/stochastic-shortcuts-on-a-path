import Appendix.RC19Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
private theorem check9_0 : sample.check ((10,17),212) entries=true := by decide +kernel
private theorem check9_1 : sample.check ((10,18),190) entries=true := by decide +kernel
private theorem check9_2 : sample.check ((11,15),160) entries=true := by decide +kernel
private theorem check9_3 : sample.check ((11,16),174) entries=true := by decide +kernel
private theorem check9_4 : sample.check ((11,17),177) entries=true := by decide +kernel
private theorem check9_5 : sample.check ((11,18),152) entries=true := by decide +kernel
private theorem check9_6 : sample.check ((12,16),133) entries=true := by decide +kernel
private theorem check9_7 : sample.check ((12,17),134) entries=true := by decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,17),212) entries && (sample.check ((10,18),190) entries && (sample.check ((11,15),160) entries && (sample.check ((11,16),174) entries && (sample.check ((11,17),177) entries && (sample.check ((11,18),152) entries && (sample.check ((12,16),133) entries && (sample.check ((12,17),134) entries && (true)))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,Bool.true_and]
end Shortcuts.Appendix.N19
