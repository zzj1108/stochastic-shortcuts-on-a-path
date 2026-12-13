import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private theorem check7_0 : sample.check ((9,14),62) entries=true := by decide +kernel
private theorem check7_1 : sample.check ((10,12),33) entries=true := by decide +kernel
private theorem check7_2 : sample.check ((10,13),44) entries=true := by decide +kernel
private theorem check7_3 : sample.check ((10,14),45) entries=true := by decide +kernel
private theorem check7_4 : sample.check ((11,13),24) entries=true := by decide +kernel
private theorem check7_5 : sample.check ((11,14),24) entries=true := by decide +kernel
private theorem check7_6 : sample.check ((12,14),13) entries=true := by decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,14),62) entries && (sample.check ((10,12),33) entries && (sample.check ((10,13),44) entries && (sample.check ((10,14),45) entries && (sample.check ((11,13),24) entries && (sample.check ((11,14),24) entries && (sample.check ((12,14),13) entries && (true))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,Bool.true_and]
end Shortcuts.Appendix.N15
