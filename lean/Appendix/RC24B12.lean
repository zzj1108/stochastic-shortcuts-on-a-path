import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private theorem check12_0 : sample.check ((11,20),584) entries=true := by decide +kernel
private theorem check12_1 : sample.check ((11,21),578) entries=true := by decide +kernel
private theorem check12_2 : sample.check ((11,22),540) entries=true := by decide +kernel
private theorem check12_3 : sample.check ((11,23),487) entries=true := by decide +kernel
private theorem check12_4 : sample.check ((12,17),404) entries=true := by decide +kernel
private theorem check12_5 : sample.check ((12,18),467) entries=true := by decide +kernel
private theorem check12_6 : sample.check ((12,19),500) entries=true := by decide +kernel
private theorem check12_7 : sample.check ((12,20),522) entries=true := by decide +kernel
private theorem check12_8 : sample.check ((12,21),512) entries=true := by decide +kernel
private theorem check12_9 : sample.check ((12,22),488) entries=true := by decide +kernel
private theorem check12_10 : sample.check ((12,23),430) entries=true := by decide +kernel
private theorem check12_11 : sample.check ((13,19),427) entries=true := by decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,20),584) entries && (sample.check ((11,21),578) entries && (sample.check ((11,22),540) entries && (sample.check ((11,23),487) entries && (sample.check ((12,17),404) entries && (sample.check ((12,18),467) entries && (sample.check ((12,19),500) entries && (sample.check ((12,20),522) entries && (sample.check ((12,21),512) entries && (sample.check ((12,22),488) entries && (sample.check ((12,23),430) entries && (sample.check ((13,19),427) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N24
