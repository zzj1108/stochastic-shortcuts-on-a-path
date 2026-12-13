import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private theorem check19_0 : sample.check ((17,35),6102) entries=true := by decide +kernel
private theorem check19_1 : sample.check ((17,36),6216) entries=true := by decide +kernel
private theorem check19_2 : sample.check ((17,37),6315) entries=true := by decide +kernel
private theorem check19_3 : sample.check ((17,38),6360) entries=true := by decide +kernel
private theorem check19_4 : sample.check ((17,39),6387) entries=true := by decide +kernel
private theorem check19_5 : sample.check ((17,40),6358) entries=true := by decide +kernel
private theorem check19_6 : sample.check ((17,41),6308) entries=true := by decide +kernel
private theorem check19_7 : sample.check ((17,42),6200) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((17,43),6068) entries=true := by decide +kernel
private theorem check19_9 : sample.check ((18,37),6090) entries=true := by decide +kernel
private theorem check19_10 : sample.check ((18,38),6163) entries=true := by decide +kernel
private theorem check19_11 : sample.check ((18,39),6180) entries=true := by decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,35),6102) entries && (sample.check ((17,36),6216) entries && (sample.check ((17,37),6315) entries && (sample.check ((17,38),6360) entries && (sample.check ((17,39),6387) entries && (sample.check ((17,40),6358) entries && (sample.check ((17,41),6308) entries && (sample.check ((17,42),6200) entries && (sample.check ((17,43),6068) entries && (sample.check ((18,37),6090) entries && (sample.check ((18,38),6163) entries && (sample.check ((18,39),6180) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N48
