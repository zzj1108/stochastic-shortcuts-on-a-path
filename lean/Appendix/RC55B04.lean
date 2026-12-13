import Appendix.RC55Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N55
open Cert
private theorem check4_0 : sample.check ((13,43),10787) entries=true := by decide +kernel
private theorem check4_1 : sample.check ((13,44),10780) entries=true := by decide +kernel
private theorem check4_2 : sample.check ((13,45),10755) entries=true := by decide +kernel
private theorem check4_3 : sample.check ((13,46),10672) entries=true := by decide +kernel
private theorem check4_4 : sample.check ((13,47),10568) entries=true := by decide +kernel
private theorem check4_5 : sample.check ((14,42),10647) entries=true := by decide +kernel
private theorem check4_6 : sample.check ((14,43),10682) entries=true := by decide +kernel
private theorem check4_7 : sample.check ((14,44),10700) entries=true := by decide +kernel
private theorem check4_8 : sample.check ((14,45),10660) entries=true := by decide +kernel
private theorem check4_9 : sample.check ((14,46),10600) entries=true := by decide +kernel
private theorem check4_10 : sample.check ((15,43),10566) entries=true := by decide +kernel
private theorem check4_11 : sample.check ((15,44),10570) entries=true := by decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,43),10787) entries && (sample.check ((13,44),10780) entries && (sample.check ((13,45),10755) entries && (sample.check ((13,46),10672) entries && (sample.check ((13,47),10568) entries && (sample.check ((14,42),10647) entries && (sample.check ((14,43),10682) entries && (sample.check ((14,44),10700) entries && (sample.check ((14,45),10660) entries && (sample.check ((14,46),10600) entries && (sample.check ((15,43),10566) entries && (sample.check ((15,44),10570) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N55
