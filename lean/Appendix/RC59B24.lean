import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private theorem check24_0 : sample.check ((19,49),12499) entries=true := by decide +kernel
private theorem check24_1 : sample.check ((19,50),12400) entries=true := by decide +kernel
private theorem check24_2 : sample.check ((19,51),12275) entries=true := by decide +kernel
private theorem check24_3 : sample.check ((19,52),12080) entries=true := by decide +kernel
private theorem check24_4 : sample.check ((19,53),11856) entries=true := by decide +kernel
private theorem check24_5 : sample.check ((20,43),11792) entries=true := by decide +kernel
private theorem check24_6 : sample.check ((20,44),11986) entries=true := by decide +kernel
private theorem check24_7 : sample.check ((20,45),12116) entries=true := by decide +kernel
private theorem check24_8 : sample.check ((20,46),12227) entries=true := by decide +kernel
private theorem check24_9 : sample.check ((20,47),12272) entries=true := by decide +kernel
private theorem check24_10 : sample.check ((20,48),12295) entries=true := by decide +kernel
private theorem check24_11 : sample.check ((20,49),12250) entries=true := by decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((19,49),12499) entries && (sample.check ((19,50),12400) entries && (sample.check ((19,51),12275) entries && (sample.check ((19,52),12080) entries && (sample.check ((19,53),11856) entries && (sample.check ((20,43),11792) entries && (sample.check ((20,44),11986) entries && (sample.check ((20,45),12116) entries && (sample.check ((20,46),12227) entries && (sample.check ((20,47),12272) entries && (sample.check ((20,48),12295) entries && (sample.check ((20,49),12250) entries && (true)))))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,check24_9,check24_10,check24_11,Bool.true_and]
end Shortcuts.Appendix.N59
