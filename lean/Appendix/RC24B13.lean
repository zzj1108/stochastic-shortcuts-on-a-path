import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private theorem check13_0 : sample.check ((13,20),446) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((13,21),452) entries=true := by decide +kernel
private theorem check13_2 : sample.check ((13,22),424) entries=true := by decide +kernel
private theorem check13_3 : sample.check ((13,23),380) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((14,20),377) entries=true := by decide +kernel
private theorem check13_5 : sample.check ((14,21),380) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,20),446) entries && (sample.check ((13,21),452) entries && (sample.check ((13,22),424) entries && (sample.check ((13,23),380) entries && (sample.check ((14,20),377) entries && (sample.check ((14,21),380) entries && (true)))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,Bool.true_and]
end Shortcuts.Appendix.N24
