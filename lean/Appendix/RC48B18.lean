import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private theorem check18_0 : sample.check ((15,44),6160) entries=true := by decide +kernel
private theorem check18_1 : sample.check ((16,34),6170) entries=true := by decide +kernel
private theorem check18_2 : sample.check ((16,35),6306) entries=true := by decide +kernel
private theorem check18_3 : sample.check ((16,36),6429) entries=true := by decide +kernel
private theorem check18_4 : sample.check ((16,37),6500) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((16,38),6555) entries=true := by decide +kernel
private theorem check18_6 : sample.check ((16,39),6556) entries=true := by decide +kernel
private theorem check18_7 : sample.check ((16,40),6538) entries=true := by decide +kernel
private theorem check18_8 : sample.check ((16,41),6464) entries=true := by decide +kernel
private theorem check18_9 : sample.check ((16,42),6368) entries=true := by decide +kernel
private theorem check18_10 : sample.check ((16,43),6214) entries=true := by decide +kernel
private theorem check18_11 : sample.check ((16,44),6035) entries=true := by decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,44),6160) entries && (sample.check ((16,34),6170) entries && (sample.check ((16,35),6306) entries && (sample.check ((16,36),6429) entries && (sample.check ((16,37),6500) entries && (sample.check ((16,38),6555) entries && (sample.check ((16,39),6556) entries && (sample.check ((16,40),6538) entries && (sample.check ((16,41),6464) entries && (sample.check ((16,42),6368) entries && (sample.check ((16,43),6214) entries && (sample.check ((16,44),6035) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N48
