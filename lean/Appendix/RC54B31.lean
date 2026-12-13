import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private theorem check31_0 : sample.check ((21,40),8304) entries=true := by decide +kernel
private theorem check31_1 : sample.check ((21,41),8473) entries=true := by decide +kernel
private theorem check31_2 : sample.check ((21,42),8580) entries=true := by decide +kernel
private theorem check31_3 : sample.check ((21,43),8667) entries=true := by decide +kernel
private theorem check31_4 : sample.check ((21,44),8690) entries=true := by decide +kernel
private theorem check31_5 : sample.check ((21,45),8690) entries=true := by decide +kernel
private theorem check31_6 : sample.check ((21,46),8624) entries=true := by decide +kernel
private theorem check31_7 : sample.check ((21,47),8532) entries=true := by decide +kernel
private theorem check31_8 : sample.check ((21,48),8372) entries=true := by decide +kernel
private theorem check31_9 : sample.check ((22,42),8283) entries=true := by decide +kernel
private theorem check31_10 : sample.check ((22,43),8360) entries=true := by decide +kernel
private theorem check31_11 : sample.check ((22,44),8415) entries=true := by decide +kernel
theorem block31 : group31.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((21,40),8304) entries && (sample.check ((21,41),8473) entries && (sample.check ((21,42),8580) entries && (sample.check ((21,43),8667) entries && (sample.check ((21,44),8690) entries && (sample.check ((21,45),8690) entries && (sample.check ((21,46),8624) entries && (sample.check ((21,47),8532) entries && (sample.check ((21,48),8372) entries && (sample.check ((22,42),8283) entries && (sample.check ((22,43),8360) entries && (sample.check ((22,44),8415) entries && (true)))))))))))))=true
  simp only [check31_0,check31_1,check31_2,check31_3,check31_4,check31_5,check31_6,check31_7,check31_8,check31_9,check31_10,check31_11,Bool.true_and]
end Shortcuts.Appendix.N54
