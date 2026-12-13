import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private theorem check10_0 : sample.check ((15,48),10976) entries=true := by decide +kernel
private theorem check10_1 : sample.check ((15,49),10824) entries=true := by decide +kernel
private theorem check10_2 : sample.check ((16,41),10784) entries=true := by decide +kernel
private theorem check10_3 : sample.check ((16,42),10920) entries=true := by decide +kernel
private theorem check10_4 : sample.check ((16,43),10998) entries=true := by decide +kernel
private theorem check10_5 : sample.check ((16,44),11059) entries=true := by decide +kernel
private theorem check10_6 : sample.check ((16,45),11060) entries=true := by decide +kernel
private theorem check10_7 : sample.check ((16,46),11041) entries=true := by decide +kernel
private theorem check10_8 : sample.check ((16,47),10960) entries=true := by decide +kernel
private theorem check10_9 : sample.check ((16,48),10856) entries=true := by decide +kernel
private theorem check10_10 : sample.check ((17,43),10820) entries=true := by decide +kernel
private theorem check10_11 : sample.check ((17,44),10868) entries=true := by decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,48),10976) entries && (sample.check ((15,49),10824) entries && (sample.check ((16,41),10784) entries && (sample.check ((16,42),10920) entries && (sample.check ((16,43),10998) entries && (sample.check ((16,44),11059) entries && (sample.check ((16,45),11060) entries && (sample.check ((16,46),11041) entries && (sample.check ((16,47),10960) entries && (sample.check ((16,48),10856) entries && (sample.check ((17,43),10820) entries && (sample.check ((17,44),10868) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N56
