import Appendix.RC42Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
private theorem check6_0 : sample.check ((12,34),4569) entries=true := by decide +kernel
private theorem check6_1 : sample.check ((12,35),4532) entries=true := by decide +kernel
private theorem check6_2 : sample.check ((12,36),4478) entries=true := by decide +kernel
private theorem check6_3 : sample.check ((13,33),4461) entries=true := by decide +kernel
private theorem check6_4 : sample.check ((13,34),4460) entries=true := by decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,34),4569) entries && (sample.check ((12,35),4532) entries && (sample.check ((12,36),4478) entries && (sample.check ((13,33),4461) entries && (sample.check ((13,34),4460) entries && (true))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,Bool.true_and]
end Shortcuts.Appendix.N42
