import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private theorem check13_0 : sample.check ((12,21),744) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((12,22),754) entries=true := by decide +kernel
private theorem check13_2 : sample.check ((12,23),730) entries=true := by decide +kernel
private theorem check13_3 : sample.check ((12,24),691) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((12,25),616) entries=true := by decide +kernel
private theorem check13_5 : sample.check ((13,20),626) entries=true := by decide +kernel
private theorem check13_6 : sample.check ((13,21),666) entries=true := by decide +kernel
private theorem check13_7 : sample.check ((13,22),672) entries=true := by decide +kernel
private theorem check13_8 : sample.check ((13,23),664) entries=true := by decide +kernel
private theorem check13_9 : sample.check ((13,24),620) entries=true := by decide +kernel
private theorem check13_10 : sample.check ((14,22),596) entries=true := by decide +kernel
private theorem check13_11 : sample.check ((14,23),584) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,21),744) entries && (sample.check ((12,22),754) entries && (sample.check ((12,23),730) entries && (sample.check ((12,24),691) entries && (sample.check ((12,25),616) entries && (sample.check ((13,20),626) entries && (sample.check ((13,21),666) entries && (sample.check ((13,22),672) entries && (sample.check ((13,23),664) entries && (sample.check ((13,24),620) entries && (sample.check ((14,22),596) entries && (sample.check ((14,23),584) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N26
