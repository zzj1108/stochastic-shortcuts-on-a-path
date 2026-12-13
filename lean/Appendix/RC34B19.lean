import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private theorem check19_0 : sample.check ((15,26),1780) entries=true := by decide +kernel
private theorem check19_1 : sample.check ((15,27),1837) entries=true := by decide +kernel
private theorem check19_2 : sample.check ((15,28),1852) entries=true := by decide +kernel
private theorem check19_3 : sample.check ((15,29),1851) entries=true := by decide +kernel
private theorem check19_4 : sample.check ((15,30),1806) entries=true := by decide +kernel
private theorem check19_5 : sample.check ((15,31),1742) entries=true := by decide +kernel
private theorem check19_6 : sample.check ((15,32),1632) entries=true := by decide +kernel
private theorem check19_7 : sample.check ((16,26),1638) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((16,27),1690) entries=true := by decide +kernel
private theorem check19_9 : sample.check ((16,28),1727) entries=true := by decide +kernel
private theorem check19_10 : sample.check ((16,29),1720) entries=true := by decide +kernel
private theorem check19_11 : sample.check ((16,30),1695) entries=true := by decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,26),1780) entries && (sample.check ((15,27),1837) entries && (sample.check ((15,28),1852) entries && (sample.check ((15,29),1851) entries && (sample.check ((15,30),1806) entries && (sample.check ((15,31),1742) entries && (sample.check ((15,32),1632) entries && (sample.check ((16,26),1638) entries && (sample.check ((16,27),1690) entries && (sample.check ((16,28),1727) entries && (sample.check ((16,29),1720) entries && (sample.check ((16,30),1695) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N34
