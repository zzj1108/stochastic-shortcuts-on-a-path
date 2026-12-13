import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private theorem check12_0 : sample.check ((11,23),958) entries=true := by decide +kernel
private theorem check12_1 : sample.check ((11,24),922) entries=true := by decide +kernel
private theorem check12_2 : sample.check ((11,25),871) entries=true := by decide +kernel
private theorem check12_3 : sample.check ((11,26),784) entries=true := by decide +kernel
private theorem check12_4 : sample.check ((12,20),822) entries=true := by decide +kernel
private theorem check12_5 : sample.check ((12,21),860) entries=true := by decide +kernel
private theorem check12_6 : sample.check ((12,22),887) entries=true := by decide +kernel
private theorem check12_7 : sample.check ((12,23),880) entries=true := by decide +kernel
private theorem check12_8 : sample.check ((12,24),859) entries=true := by decide +kernel
private theorem check12_9 : sample.check ((12,25),802) entries=true := by decide +kernel
private theorem check12_10 : sample.check ((13,21),773) entries=true := by decide +kernel
private theorem check12_11 : sample.check ((13,22),796) entries=true := by decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,23),958) entries && (sample.check ((11,24),922) entries && (sample.check ((11,25),871) entries && (sample.check ((11,26),784) entries && (sample.check ((12,20),822) entries && (sample.check ((12,21),860) entries && (sample.check ((12,22),887) entries && (sample.check ((12,23),880) entries && (sample.check ((12,24),859) entries && (sample.check ((12,25),802) entries && (sample.check ((13,21),773) entries && (sample.check ((13,22),796) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N27
