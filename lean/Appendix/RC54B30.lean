import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private theorem check30_0 : sample.check ((20,38),8220) entries=true := by decide +kernel
private theorem check30_1 : sample.check ((20,39),8430) entries=true := by decide +kernel
private theorem check30_2 : sample.check ((20,40),8625) entries=true := by decide +kernel
private theorem check30_3 : sample.check ((20,41),8760) entries=true := by decide +kernel
private theorem check30_4 : sample.check ((20,42),8877) entries=true := by decide +kernel
private theorem check30_5 : sample.check ((20,43),8932) entries=true := by decide +kernel
private theorem check30_6 : sample.check ((20,44),8966) entries=true := by decide +kernel
private theorem check30_7 : sample.check ((20,45),8936) entries=true := by decide +kernel
private theorem check30_8 : sample.check ((20,46),8882) entries=true := by decide +kernel
private theorem check30_9 : sample.check ((20,47),8762) entries=true := by decide +kernel
private theorem check30_10 : sample.check ((20,48),8615) entries=true := by decide +kernel
private theorem check30_11 : sample.check ((20,49),8400) entries=true := by decide +kernel
theorem block30 : group30.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((20,38),8220) entries && (sample.check ((20,39),8430) entries && (sample.check ((20,40),8625) entries && (sample.check ((20,41),8760) entries && (sample.check ((20,42),8877) entries && (sample.check ((20,43),8932) entries && (sample.check ((20,44),8966) entries && (sample.check ((20,45),8936) entries && (sample.check ((20,46),8882) entries && (sample.check ((20,47),8762) entries && (sample.check ((20,48),8615) entries && (sample.check ((20,49),8400) entries && (true)))))))))))))=true
  simp only [check30_0,check30_1,check30_2,check30_3,check30_4,check30_5,check30_6,check30_7,check30_8,check30_9,check30_10,check30_11,Bool.true_and]
end Shortcuts.Appendix.N54
