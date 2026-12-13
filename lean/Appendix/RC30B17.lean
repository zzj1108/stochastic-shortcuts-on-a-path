import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private theorem check17_0 : sample.check ((13,28),1134) entries=true := by decide +kernel
private theorem check17_1 : sample.check ((13,29),1036) entries=true := by decide +kernel
private theorem check17_2 : sample.check ((14,21),956) entries=true := by decide +kernel
private theorem check17_3 : sample.check ((14,22),1052) entries=true := by decide +kernel
private theorem check17_4 : sample.check ((14,23),1112) entries=true := by decide +kernel
private theorem check17_5 : sample.check ((14,24),1160) entries=true := by decide +kernel
private theorem check17_6 : sample.check ((14,25),1170) entries=true := by decide +kernel
private theorem check17_7 : sample.check ((14,26),1165) entries=true := by decide +kernel
private theorem check17_8 : sample.check ((14,27),1120) entries=true := by decide +kernel
private theorem check17_9 : sample.check ((14,28),1057) entries=true := by decide +kernel
private theorem check17_10 : sample.check ((14,29),952) entries=true := by decide +kernel
private theorem check17_11 : sample.check ((15,22),914) entries=true := by decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,28),1134) entries && (sample.check ((13,29),1036) entries && (sample.check ((14,21),956) entries && (sample.check ((14,22),1052) entries && (sample.check ((14,23),1112) entries && (sample.check ((14,24),1160) entries && (sample.check ((14,25),1170) entries && (sample.check ((14,26),1165) entries && (sample.check ((14,27),1120) entries && (sample.check ((14,28),1057) entries && (sample.check ((14,29),952) entries && (sample.check ((15,22),914) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N30
