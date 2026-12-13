import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private theorem check18_0 : sample.check ((13,33),1685) entries=true := by decide +kernel
private theorem check18_1 : sample.check ((14,23),1640) entries=true := by decide +kernel
private theorem check18_2 : sample.check ((14,24),1764) entries=true := by decide +kernel
private theorem check18_3 : sample.check ((14,25),1850) entries=true := by decide +kernel
private theorem check18_4 : sample.check ((14,26),1925) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((14,27),1960) entries=true := by decide +kernel
private theorem check18_6 : sample.check ((14,28),1981) entries=true := by decide +kernel
private theorem check18_7 : sample.check ((14,29),1960) entries=true := by decide +kernel
private theorem check18_8 : sample.check ((14,30),1922) entries=true := by decide +kernel
private theorem check18_9 : sample.check ((14,31),1840) entries=true := by decide +kernel
private theorem check18_10 : sample.check ((14,32),1738) entries=true := by decide +kernel
private theorem check18_11 : sample.check ((15,25),1710) entries=true := by decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,33),1685) entries && (sample.check ((14,23),1640) entries && (sample.check ((14,24),1764) entries && (sample.check ((14,25),1850) entries && (sample.check ((14,26),1925) entries && (sample.check ((14,27),1960) entries && (sample.check ((14,28),1981) entries && (sample.check ((14,29),1960) entries && (sample.check ((14,30),1922) entries && (sample.check ((14,31),1840) entries && (sample.check ((14,32),1738) entries && (sample.check ((15,25),1710) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N34
