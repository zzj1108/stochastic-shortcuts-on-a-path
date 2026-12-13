import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private theorem check23_0 : sample.check ((18,51),12464) entries=true := by decide +kernel
private theorem check23_1 : sample.check ((18,52),12285) entries=true := by decide +kernel
private theorem check23_2 : sample.check ((18,53),12036) entries=true := by decide +kernel
private theorem check23_3 : sample.check ((18,54),11757) entries=true := by decide +kernel
private theorem check23_4 : sample.check ((19,41),11645) entries=true := by decide +kernel
private theorem check23_5 : sample.check ((19,42),11880) entries=true := by decide +kernel
private theorem check23_6 : sample.check ((19,43),12101) entries=true := by decide +kernel
private theorem check23_7 : sample.check ((19,44),12260) entries=true := by decide +kernel
private theorem check23_8 : sample.check ((19,45),12402) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((19,46),12480) entries=true := by decide +kernel
private theorem check23_10 : sample.check ((19,47),12538) entries=true := by decide +kernel
private theorem check23_11 : sample.check ((19,48),12530) entries=true := by decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,51),12464) entries && (sample.check ((18,52),12285) entries && (sample.check ((18,53),12036) entries && (sample.check ((18,54),11757) entries && (sample.check ((19,41),11645) entries && (sample.check ((19,42),11880) entries && (sample.check ((19,43),12101) entries && (sample.check ((19,44),12260) entries && (sample.check ((19,45),12402) entries && (sample.check ((19,46),12480) entries && (sample.check ((19,47),12538) entries && (sample.check ((19,48),12530) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N59
