import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private theorem check24_0 : sample.check ((19,53),12772) entries=true := by decide +kernel
private theorem check24_1 : sample.check ((19,54),12512) entries=true := by decide +kernel
private theorem check24_2 : sample.check ((20,43),12364) entries=true := by decide +kernel
private theorem check24_3 : sample.check ((20,44),12590) entries=true := by decide +kernel
private theorem check24_4 : sample.check ((20,45),12752) entries=true := by decide +kernel
private theorem check24_5 : sample.check ((20,46),12896) entries=true := by decide +kernel
private theorem check24_6 : sample.check ((20,47),12974) entries=true := by decide +kernel
private theorem check24_7 : sample.check ((20,48),13031) entries=true := by decide +kernel
private theorem check24_8 : sample.check ((20,49),13020) entries=true := by decide +kernel
private theorem check24_9 : sample.check ((20,50),12985) entries=true := by decide +kernel
private theorem check24_10 : sample.check ((20,51),12880) entries=true := by decide +kernel
private theorem check24_11 : sample.check ((20,52),12748) entries=true := by decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((19,53),12772) entries && (sample.check ((19,54),12512) entries && (sample.check ((20,43),12364) entries && (sample.check ((20,44),12590) entries && (sample.check ((20,45),12752) entries && (sample.check ((20,46),12896) entries && (sample.check ((20,47),12974) entries && (sample.check ((20,48),13031) entries && (sample.check ((20,49),13020) entries && (sample.check ((20,50),12985) entries && (sample.check ((20,51),12880) entries && (sample.check ((20,52),12748) entries && (true)))))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,check24_9,check24_10,check24_11,Bool.true_and]
end Shortcuts.Appendix.N60
