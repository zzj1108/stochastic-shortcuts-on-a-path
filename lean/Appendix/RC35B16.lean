import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private theorem check16_0 : sample.check ((13,33),2032) entries=true := by decide +kernel
private theorem check16_1 : sample.check ((14,26),2115) entries=true := by decide +kernel
private theorem check16_2 : sample.check ((14,27),2170) entries=true := by decide +kernel
private theorem check16_3 : sample.check ((14,28),2212) entries=true := by decide +kernel
private theorem check16_4 : sample.check ((14,29),2212) entries=true := by decide +kernel
private theorem check16_5 : sample.check ((14,30),2196) entries=true := by decide +kernel
private theorem check16_6 : sample.check ((14,31),2136) entries=true := by decide +kernel
private theorem check16_7 : sample.check ((14,32),2057) entries=true := by decide +kernel
private theorem check16_8 : sample.check ((15,27),2038) entries=true := by decide +kernel
private theorem check16_9 : sample.check ((15,28),2074) entries=true := by decide +kernel
private theorem check16_10 : sample.check ((15,29),2095) entries=true := by decide +kernel
private theorem check16_11 : sample.check ((15,30),2072) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,33),2032) entries && (sample.check ((14,26),2115) entries && (sample.check ((14,27),2170) entries && (sample.check ((14,28),2212) entries && (sample.check ((14,29),2212) entries && (sample.check ((14,30),2196) entries && (sample.check ((14,31),2136) entries && (sample.check ((14,32),2057) entries && (sample.check ((15,27),2038) entries && (sample.check ((15,28),2074) entries && (sample.check ((15,29),2095) entries && (sample.check ((15,30),2072) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N35
