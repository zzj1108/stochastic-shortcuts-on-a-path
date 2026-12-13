import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private theorem check19_0 : sample.check ((16,34),3699) entries=true := by decide +kernel
private theorem check19_1 : sample.check ((16,35),3660) entries=true := by decide +kernel
private theorem check19_2 : sample.check ((16,36),3601) entries=true := by decide +kernel
private theorem check19_3 : sample.check ((17,33),3525) entries=true := by decide +kernel
private theorem check19_4 : sample.check ((17,34),3528) entries=true := by decide +kernel
private theorem check19_5 : sample.check ((17,35),3512) entries=true := by decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,34),3699) entries && (sample.check ((16,35),3660) entries && (sample.check ((16,36),3601) entries && (sample.check ((17,33),3525) entries && (sample.check ((17,34),3528) entries && (sample.check ((17,35),3512) entries && (true)))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,Bool.true_and]
end Shortcuts.Appendix.N41
