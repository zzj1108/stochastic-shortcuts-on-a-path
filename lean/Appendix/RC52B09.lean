import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private theorem check9_0 : sample.check ((15,43),8763) entries=true := by decide +kernel
private theorem check9_1 : sample.check ((15,44),8680) entries=true := by decide +kernel
private theorem check9_2 : sample.check ((15,45),8575) entries=true := by decide +kernel
private theorem check9_3 : sample.check ((16,40),8586) entries=true := by decide +kernel
private theorem check9_4 : sample.check ((16,41),8624) entries=true := by decide +kernel
private theorem check9_5 : sample.check ((16,42),8644) entries=true := by decide +kernel
private theorem check9_6 : sample.check ((16,43),8606) entries=true := by decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,43),8763) entries && (sample.check ((15,44),8680) entries && (sample.check ((15,45),8575) entries && (sample.check ((16,40),8586) entries && (sample.check ((16,41),8624) entries && (sample.check ((16,42),8644) entries && (sample.check ((16,43),8606) entries && (true))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,Bool.true_and]
end Shortcuts.Appendix.N52
