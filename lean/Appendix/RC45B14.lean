import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private theorem check14_0 : sample.check ((16,35),5172) entries=true := by decide +kernel
private theorem check14_1 : sample.check ((16,36),5217) entries=true := by decide +kernel
private theorem check14_2 : sample.check ((16,37),5210) entries=true := by decide +kernel
private theorem check14_3 : sample.check ((16,38),5184) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,35),5172) entries && (sample.check ((16,36),5217) entries && (sample.check ((16,37),5210) entries && (sample.check ((16,38),5184) entries && (true)))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,Bool.true_and]
end Shortcuts.Appendix.N45
