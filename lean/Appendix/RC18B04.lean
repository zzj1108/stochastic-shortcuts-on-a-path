import Appendix.RC18Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N18
open Cert
private theorem check4_0 : sample.check ((6,15),296) entries=true := by decide +kernel
private theorem check4_1 : sample.check ((6,16),284) entries=true := by decide +kernel
private theorem check4_2 : sample.check ((6,17),250) entries=true := by decide +kernel
private theorem check4_3 : sample.check ((7,13),253) entries=true := by decide +kernel
private theorem check4_4 : sample.check ((7,14),266) entries=true := by decide +kernel
private theorem check4_5 : sample.check ((7,15),272) entries=true := by decide +kernel
private theorem check4_6 : sample.check ((7,16),256) entries=true := by decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,15),296) entries && (sample.check ((6,16),284) entries && (sample.check ((6,17),250) entries && (sample.check ((7,13),253) entries && (sample.check ((7,14),266) entries && (sample.check ((7,15),272) entries && (sample.check ((7,16),256) entries && (true))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,Bool.true_and]
end Shortcuts.Appendix.N18
