import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private theorem check20_0 : sample.check ((16,45),7770) entries=true := by decide +kernel
private theorem check20_1 : sample.check ((16,46),7596) entries=true := by decide +kernel
private theorem check20_2 : sample.check ((16,47),7360) entries=true := by decide +kernel
private theorem check20_3 : sample.check ((17,36),7404) entries=true := by decide +kernel
private theorem check20_4 : sample.check ((17,37),7584) entries=true := by decide +kernel
private theorem check20_5 : sample.check ((17,38),7710) entries=true := by decide +kernel
private theorem check20_6 : sample.check ((17,39),7821) entries=true := by decide +kernel
private theorem check20_7 : sample.check ((17,40),7876) entries=true := by decide +kernel
private theorem check20_8 : sample.check ((17,41),7913) entries=true := by decide +kernel
private theorem check20_9 : sample.check ((17,42),7892) entries=true := by decide +kernel
private theorem check20_10 : sample.check ((17,43),7850) entries=true := by decide +kernel
private theorem check20_11 : sample.check ((17,44),7748) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,45),7770) entries && (sample.check ((16,46),7596) entries && (sample.check ((16,47),7360) entries && (sample.check ((17,36),7404) entries && (sample.check ((17,37),7584) entries && (sample.check ((17,38),7710) entries && (sample.check ((17,39),7821) entries && (sample.check ((17,40),7876) entries && (sample.check ((17,41),7913) entries && (sample.check ((17,42),7892) entries && (sample.check ((17,43),7850) entries && (sample.check ((17,44),7748) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N51
