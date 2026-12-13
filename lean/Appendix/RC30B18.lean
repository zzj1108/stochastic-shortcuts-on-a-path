import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private theorem check18_0 : sample.check ((15,23),996) entries=true := by decide +kernel
private theorem check18_1 : sample.check ((15,24),1040) entries=true := by decide +kernel
private theorem check18_2 : sample.check ((15,25),1070) entries=true := by decide +kernel
private theorem check18_3 : sample.check ((15,26),1060) entries=true := by decide +kernel
private theorem check18_4 : sample.check ((15,27),1033) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((15,28),964) entries=true := by decide +kernel
private theorem check18_6 : sample.check ((16,24),926) entries=true := by decide +kernel
private theorem check18_7 : sample.check ((16,25),952) entries=true := by decide +kernel
private theorem check18_8 : sample.check ((16,26),962) entries=true := by decide +kernel
private theorem check18_9 : sample.check ((16,27),930) entries=true := by decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,23),996) entries && (sample.check ((15,24),1040) entries && (sample.check ((15,25),1070) entries && (sample.check ((15,26),1060) entries && (sample.check ((15,27),1033) entries && (sample.check ((15,28),964) entries && (sample.check ((16,24),926) entries && (sample.check ((16,25),952) entries && (sample.check ((16,26),962) entries && (sample.check ((16,27),930) entries && (true)))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,Bool.true_and]
end Shortcuts.Appendix.N30
