import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private theorem check29_0 : sample.check ((19,39),8739) entries=true := by decide +kernel
private theorem check29_1 : sample.check ((19,40),8900) entries=true := by decide +kernel
private theorem check29_2 : sample.check ((19,41),9045) entries=true := by decide +kernel
private theorem check29_3 : sample.check ((19,42),9130) entries=true := by decide +kernel
private theorem check29_4 : sample.check ((19,43),9196) entries=true := by decide +kernel
private theorem check29_5 : sample.check ((19,44),9200) entries=true := by decide +kernel
private theorem check29_6 : sample.check ((19,45),9182) entries=true := by decide +kernel
private theorem check29_7 : sample.check ((19,46),9100) entries=true := by decide +kernel
private theorem check29_8 : sample.check ((19,47),8993) entries=true := by decide +kernel
private theorem check29_9 : sample.check ((19,48),8820) entries=true := by decide +kernel
private theorem check29_10 : sample.check ((19,49),8619) entries=true := by decide +kernel
private theorem check29_11 : sample.check ((19,50),8350) entries=true := by decide +kernel
theorem block29 : group29.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((19,39),8739) entries && (sample.check ((19,40),8900) entries && (sample.check ((19,41),9045) entries && (sample.check ((19,42),9130) entries && (sample.check ((19,43),9196) entries && (sample.check ((19,44),9200) entries && (sample.check ((19,45),9182) entries && (sample.check ((19,46),9100) entries && (sample.check ((19,47),8993) entries && (sample.check ((19,48),8820) entries && (sample.check ((19,49),8619) entries && (sample.check ((19,50),8350) entries && (true)))))))))))))=true
  simp only [check29_0,check29_1,check29_2,check29_3,check29_4,check29_5,check29_6,check29_7,check29_8,check29_9,check29_10,check29_11,Bool.true_and]
end Shortcuts.Appendix.N54
