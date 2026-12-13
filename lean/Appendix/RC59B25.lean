import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private theorem check25_0 : sample.check ((20,50),12180) entries=true := by decide +kernel
private theorem check25_1 : sample.check ((20,51),12040) entries=true := by decide +kernel
private theorem check25_2 : sample.check ((20,52),11872) entries=true := by decide +kernel
private theorem check25_3 : sample.check ((20,53),11632) entries=true := by decide +kernel
private theorem check25_4 : sample.check ((21,44),11660) entries=true := by decide +kernel
private theorem check25_5 : sample.check ((21,45),11825) entries=true := by decide +kernel
private theorem check25_6 : sample.check ((21,46),11924) entries=true := by decide +kernel
private theorem check25_7 : sample.check ((21,47),12002) entries=true := by decide +kernel
private theorem check25_8 : sample.check ((21,48),12012) entries=true := by decide +kernel
private theorem check25_9 : sample.check ((21,49),11998) entries=true := by decide +kernel
private theorem check25_10 : sample.check ((21,50),11914) entries=true := by decide +kernel
private theorem check25_11 : sample.check ((21,51),11803) entries=true := by decide +kernel
theorem block25 : group25.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((20,50),12180) entries && (sample.check ((20,51),12040) entries && (sample.check ((20,52),11872) entries && (sample.check ((20,53),11632) entries && (sample.check ((21,44),11660) entries && (sample.check ((21,45),11825) entries && (sample.check ((21,46),11924) entries && (sample.check ((21,47),12002) entries && (sample.check ((21,48),12012) entries && (sample.check ((21,49),11998) entries && (sample.check ((21,50),11914) entries && (sample.check ((21,51),11803) entries && (true)))))))))))))=true
  simp only [check25_0,check25_1,check25_2,check25_3,check25_4,check25_5,check25_6,check25_7,check25_8,check25_9,check25_10,check25_11,Bool.true_and]
end Shortcuts.Appendix.N59
