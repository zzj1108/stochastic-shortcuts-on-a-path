import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private theorem check25_0 : sample.check ((20,53),12544) entries=true := by decide +kernel
private theorem check25_1 : sample.check ((21,45),12452) entries=true := by decide +kernel
private theorem check25_2 : sample.check ((21,46),12584) entries=true := by decide +kernel
private theorem check25_3 : sample.check ((21,47),12696) entries=true := by decide +kernel
private theorem check25_4 : sample.check ((21,48),12740) entries=true := by decide +kernel
private theorem check25_5 : sample.check ((21,49),12761) entries=true := by decide +kernel
private theorem check25_6 : sample.check ((21,50),12712) entries=true := by decide +kernel
private theorem check25_7 : sample.check ((21,51),12637) entries=true := by decide +kernel
private theorem check25_8 : sample.check ((21,52),12490) entries=true := by decide +kernel
private theorem check25_9 : sample.check ((22,47),12368) entries=true := by decide +kernel
private theorem check25_10 : sample.check ((22,48),12446) entries=true := by decide +kernel
private theorem check25_11 : sample.check ((22,49),12454) entries=true := by decide +kernel
theorem block25 : group25.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((20,53),12544) entries && (sample.check ((21,45),12452) entries && (sample.check ((21,46),12584) entries && (sample.check ((21,47),12696) entries && (sample.check ((21,48),12740) entries && (sample.check ((21,49),12761) entries && (sample.check ((21,50),12712) entries && (sample.check ((21,51),12637) entries && (sample.check ((21,52),12490) entries && (sample.check ((22,47),12368) entries && (sample.check ((22,48),12446) entries && (sample.check ((22,49),12454) entries && (true)))))))))))))=true
  simp only [check25_0,check25_1,check25_2,check25_3,check25_4,check25_5,check25_6,check25_7,check25_8,check25_9,check25_10,check25_11,Bool.true_and]
end Shortcuts.Appendix.N60
