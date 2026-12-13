import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private theorem check24_0 : sample.check ((19,48),11046) entries=true := by decide +kernel
private theorem check24_1 : sample.check ((19,49),10947) entries=true := by decide +kernel
private theorem check24_2 : sample.check ((19,50),10780) entries=true := by decide +kernel
private theorem check24_3 : sample.check ((19,51),10585) entries=true := by decide +kernel
private theorem check24_4 : sample.check ((20,42),10500) entries=true := by decide +kernel
private theorem check24_5 : sample.check ((20,43),10648) entries=true := by decide +kernel
private theorem check24_6 : sample.check ((20,44),10778) entries=true := by decide +kernel
private theorem check24_7 : sample.check ((20,45),10844) entries=true := by decide +kernel
private theorem check24_8 : sample.check ((20,46),10889) entries=true := by decide +kernel
private theorem check24_9 : sample.check ((20,47),10868) entries=true := by decide +kernel
private theorem check24_10 : sample.check ((20,48),10823) entries=true := by decide +kernel
private theorem check24_11 : sample.check ((20,49),10710) entries=true := by decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((19,48),11046) entries && (sample.check ((19,49),10947) entries && (sample.check ((19,50),10780) entries && (sample.check ((19,51),10585) entries && (sample.check ((20,42),10500) entries && (sample.check ((20,43),10648) entries && (sample.check ((20,44),10778) entries && (sample.check ((20,45),10844) entries && (sample.check ((20,46),10889) entries && (sample.check ((20,47),10868) entries && (sample.check ((20,48),10823) entries && (sample.check ((20,49),10710) entries && (true)))))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,check24_9,check24_10,check24_11,Bool.true_and]
end Shortcuts.Appendix.N57
