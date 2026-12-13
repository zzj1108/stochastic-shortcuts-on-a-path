import Appendix.RC22Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N22
open Cert
private theorem check6_0 : sample.check ((8,20),503) entries=true := by decide +kernel
private theorem check6_1 : sample.check ((9,17),490) entries=true := by decide +kernel
private theorem check6_2 : sample.check ((9,18),496) entries=true := by decide +kernel
private theorem check6_3 : sample.check ((9,19),492) entries=true := by decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,20),503) entries && (sample.check ((9,17),490) entries && (sample.check ((9,18),496) entries && (sample.check ((9,19),492) entries && (true)))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,Bool.true_and]
end Shortcuts.Appendix.N22
