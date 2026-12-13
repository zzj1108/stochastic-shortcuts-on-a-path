import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private theorem check15_0 : sample.check ((13,25),1812) entries=true := by decide +kernel
private theorem check15_1 : sample.check ((13,26),1846) entries=true := by decide +kernel
private theorem check15_2 : sample.check ((13,27),1867) entries=true := by decide +kernel
private theorem check15_3 : sample.check ((13,28),1848) entries=true := by decide +kernel
private theorem check15_4 : sample.check ((13,29),1813) entries=true := by decide +kernel
private theorem check15_5 : sample.check ((13,30),1736) entries=true := by decide +kernel
private theorem check15_6 : sample.check ((13,31),1640) entries=true := by decide +kernel
private theorem check15_7 : sample.check ((14,25),1680) entries=true := by decide +kernel
private theorem check15_8 : sample.check ((14,26),1735) entries=true := by decide +kernel
private theorem check15_9 : sample.check ((14,27),1750) entries=true := by decide +kernel
private theorem check15_10 : sample.check ((14,28),1750) entries=true := by decide +kernel
private theorem check15_11 : sample.check ((14,29),1708) entries=true := by decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,25),1812) entries && (sample.check ((13,26),1846) entries && (sample.check ((13,27),1867) entries && (sample.check ((13,28),1848) entries && (sample.check ((13,29),1813) entries && (sample.check ((13,30),1736) entries && (sample.check ((13,31),1640) entries && (sample.check ((14,25),1680) entries && (sample.check ((14,26),1735) entries && (sample.check ((14,27),1750) entries && (sample.check ((14,28),1750) entries && (sample.check ((14,29),1708) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N33
