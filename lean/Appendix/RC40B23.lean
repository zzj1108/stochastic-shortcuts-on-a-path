import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private theorem check23_0 : sample.check ((16,33),3360) entries=true := by decide +kernel
private theorem check23_1 : sample.check ((16,34),3346) entries=true := by decide +kernel
private theorem check23_2 : sample.check ((16,35),3282) entries=true := by decide +kernel
private theorem check23_3 : sample.check ((16,36),3197) entries=true := by decide +kernel
private theorem check23_4 : sample.check ((16,37),3060) entries=true := by decide +kernel
private theorem check23_5 : sample.check ((16,38),2899) entries=true := by decide +kernel
private theorem check23_6 : sample.check ((17,29),2933) entries=true := by decide +kernel
private theorem check23_7 : sample.check ((17,30),3040) entries=true := by decide +kernel
private theorem check23_8 : sample.check ((17,31),3133) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((17,32),3178) entries=true := by decide +kernel
private theorem check23_10 : sample.check ((17,33),3206) entries=true := by decide +kernel
private theorem check23_11 : sample.check ((17,34),3184) entries=true := by decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,33),3360) entries && (sample.check ((16,34),3346) entries && (sample.check ((16,35),3282) entries && (sample.check ((16,36),3197) entries && (sample.check ((16,37),3060) entries && (sample.check ((16,38),2899) entries && (sample.check ((17,29),2933) entries && (sample.check ((17,30),3040) entries && (sample.check ((17,31),3133) entries && (sample.check ((17,32),3178) entries && (sample.check ((17,33),3206) entries && (sample.check ((17,34),3184) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N40
