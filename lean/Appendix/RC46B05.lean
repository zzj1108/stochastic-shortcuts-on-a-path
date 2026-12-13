import Appendix.RC46Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
private theorem check5_0 : sample.check ((12,38),6130) entries=true := by decide +kernel
private theorem check5_1 : sample.check ((12,39),6058) entries=true := by decide +kernel
private theorem check5_2 : sample.check ((13,35),6019) entries=true := by decide +kernel
private theorem check5_3 : sample.check ((13,36),6050) entries=true := by decide +kernel
private theorem check5_4 : sample.check ((13,37),6066) entries=true := by decide +kernel
private theorem check5_5 : sample.check ((13,38),6032) entries=true := by decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,38),6130) entries && (sample.check ((12,39),6058) entries && (sample.check ((13,35),6019) entries && (sample.check ((13,36),6050) entries && (sample.check ((13,37),6066) entries && (sample.check ((13,38),6032) entries && (true)))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,Bool.true_and]
end Shortcuts.Appendix.N46
