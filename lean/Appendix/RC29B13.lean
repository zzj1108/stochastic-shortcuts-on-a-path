import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private theorem check13_0 : sample.check ((11,27),1137) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((11,28),1032) entries=true := by decide +kernel
private theorem check13_2 : sample.check ((12,20),1022) entries=true := by decide +kernel
private theorem check13_3 : sample.check ((12,21),1092) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((12,22),1153) entries=true := by decide +kernel
private theorem check13_5 : sample.check ((12,23),1180) entries=true := by decide +kernel
private theorem check13_6 : sample.check ((12,24),1195) entries=true := by decide +kernel
private theorem check13_7 : sample.check ((12,25),1174) entries=true := by decide +kernel
private theorem check13_8 : sample.check ((12,26),1138) entries=true := by decide +kernel
private theorem check13_9 : sample.check ((12,27),1064) entries=true := by decide +kernel
private theorem check13_10 : sample.check ((13,21),987) entries=true := by decide +kernel
private theorem check13_11 : sample.check ((13,22),1044) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,27),1137) entries && (sample.check ((11,28),1032) entries && (sample.check ((12,20),1022) entries && (sample.check ((12,21),1092) entries && (sample.check ((12,22),1153) entries && (sample.check ((12,23),1180) entries && (sample.check ((12,24),1195) entries && (sample.check ((12,25),1174) entries && (sample.check ((12,26),1138) entries && (sample.check ((12,27),1064) entries && (sample.check ((13,21),987) entries && (sample.check ((13,22),1044) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N29
