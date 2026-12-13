import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private theorem check23_0 : sample.check ((18,48),11266) entries=true := by decide +kernel
private theorem check23_1 : sample.check ((18,49),11140) entries=true := by decide +kernel
private theorem check23_2 : sample.check ((18,50),10988) entries=true := by decide +kernel
private theorem check23_3 : sample.check ((18,51),10768) entries=true := by decide +kernel
private theorem check23_4 : sample.check ((18,52),10519) entries=true := by decide +kernel
private theorem check23_5 : sample.check ((19,41),10605) entries=true := by decide +kernel
private theorem check23_6 : sample.check ((19,42),10780) entries=true := by decide +kernel
private theorem check23_7 : sample.check ((19,43),10939) entries=true := by decide +kernel
private theorem check23_8 : sample.check ((19,44),11036) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((19,45),11114) entries=true := by decide +kernel
private theorem check23_10 : sample.check ((19,46),11128) entries=true := by decide +kernel
private theorem check23_11 : sample.check ((19,47),11120) entries=true := by decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,48),11266) entries && (sample.check ((18,49),11140) entries && (sample.check ((18,50),10988) entries && (sample.check ((18,51),10768) entries && (sample.check ((18,52),10519) entries && (sample.check ((19,41),10605) entries && (sample.check ((19,42),10780) entries && (sample.check ((19,43),10939) entries && (sample.check ((19,44),11036) entries && (sample.check ((19,45),11114) entries && (sample.check ((19,46),11128) entries && (sample.check ((19,47),11120) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N57
