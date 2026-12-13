import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private theorem check28_0 : sample.check ((20,39),6630) entries=true := by decide +kernel
private theorem check28_1 : sample.check ((20,40),6705) entries=true := by decide +kernel
private theorem check28_2 : sample.check ((20,41),6720) entries=true := by decide +kernel
private theorem check28_3 : sample.check ((20,42),6713) entries=true := by decide +kernel
private theorem check28_4 : sample.check ((20,43),6644) entries=true := by decide +kernel
private theorem check28_5 : sample.check ((20,44),6550) entries=true := by decide +kernel
private theorem check28_6 : sample.check ((21,41),6477) entries=true := by decide +kernel
private theorem check28_7 : sample.check ((21,42),6460) entries=true := by decide +kernel
theorem block28 : group28.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((20,39),6630) entries && (sample.check ((20,40),6705) entries && (sample.check ((20,41),6720) entries && (sample.check ((20,42),6713) entries && (sample.check ((20,43),6644) entries && (sample.check ((20,44),6550) entries && (sample.check ((21,41),6477) entries && (sample.check ((21,42),6460) entries && (true)))))))))=true
  simp only [check28_0,check28_1,check28_2,check28_3,check28_4,check28_5,check28_6,check28_7,Bool.true_and]
end Shortcuts.Appendix.N50
