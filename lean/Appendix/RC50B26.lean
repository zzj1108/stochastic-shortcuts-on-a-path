import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private theorem check26_0 : sample.check ((17,47),6501) entries=true := by decide +kernel
private theorem check26_1 : sample.check ((18,35),6576) entries=true := by decide +kernel
private theorem check26_2 : sample.check ((18,36),6774) entries=true := by decide +kernel
private theorem check26_3 : sample.check ((18,37),6918) entries=true := by decide +kernel
private theorem check26_4 : sample.check ((18,38),7047) entries=true := by decide +kernel
private theorem check26_5 : sample.check ((18,39),7120) entries=true := by decide +kernel
private theorem check26_6 : sample.check ((18,40),7175) entries=true := by decide +kernel
private theorem check26_7 : sample.check ((18,41),7172) entries=true := by decide +kernel
private theorem check26_8 : sample.check ((18,42),7148) entries=true := by decide +kernel
private theorem check26_9 : sample.check ((18,43),7064) entries=true := by decide +kernel
private theorem check26_10 : sample.check ((18,44),6956) entries=true := by decide +kernel
private theorem check26_11 : sample.check ((18,45),6786) entries=true := by decide +kernel
theorem block26 : group26.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,47),6501) entries && (sample.check ((18,35),6576) entries && (sample.check ((18,36),6774) entries && (sample.check ((18,37),6918) entries && (sample.check ((18,38),7047) entries && (sample.check ((18,39),7120) entries && (sample.check ((18,40),7175) entries && (sample.check ((18,41),7172) entries && (sample.check ((18,42),7148) entries && (sample.check ((18,43),7064) entries && (sample.check ((18,44),6956) entries && (sample.check ((18,45),6786) entries && (true)))))))))))))=true
  simp only [check26_0,check26_1,check26_2,check26_3,check26_4,check26_5,check26_6,check26_7,check26_8,check26_9,check26_10,check26_11,Bool.true_and]
end Shortcuts.Appendix.N50
