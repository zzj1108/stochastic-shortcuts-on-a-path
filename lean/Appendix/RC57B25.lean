import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private theorem check25_0 : sample.check ((20,50),10570) entries=true := by decide +kernel
private theorem check25_1 : sample.check ((21,44),10472) entries=true := by decide +kernel
private theorem check25_2 : sample.check ((21,45),10571) entries=true := by decide +kernel
private theorem check25_3 : sample.check ((21,46),10604) entries=true := by decide +kernel
private theorem check25_4 : sample.check ((21,47),10614) entries=true := by decide +kernel
private theorem check25_5 : sample.check ((21,48),10556) entries=true := by decide +kernel
private theorem check25_6 : sample.check ((21,49),10472) entries=true := by decide +kernel
theorem block25 : group25.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((20,50),10570) entries && (sample.check ((21,44),10472) entries && (sample.check ((21,45),10571) entries && (sample.check ((21,46),10604) entries && (sample.check ((21,47),10614) entries && (sample.check ((21,48),10556) entries && (sample.check ((21,49),10472) entries && (true))))))))=true
  simp only [check25_0,check25_1,check25_2,check25_3,check25_4,check25_5,check25_6,Bool.true_and]
end Shortcuts.Appendix.N57
