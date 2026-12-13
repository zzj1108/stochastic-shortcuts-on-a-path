import Appendix.RC32Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N32
open Cert
private theorem check6_0 : sample.check ((10,25),1904) entries=true := by decide +kernel
private theorem check6_1 : sample.check ((10,26),1914) entries=true := by decide +kernel
private theorem check6_2 : sample.check ((10,27),1888) entries=true := by decide +kernel
private theorem check6_3 : sample.check ((10,28),1848) entries=true := by decide +kernel
private theorem check6_4 : sample.check ((11,25),1831) entries=true := by decide +kernel
private theorem check6_5 : sample.check ((11,26),1834) entries=true := by decide +kernel
private theorem check6_6 : sample.check ((11,27),1824) entries=true := by decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,25),1904) entries && (sample.check ((10,26),1914) entries && (sample.check ((10,27),1888) entries && (sample.check ((10,28),1848) entries && (sample.check ((11,25),1831) entries && (sample.check ((11,26),1834) entries && (sample.check ((11,27),1824) entries && (true))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,Bool.true_and]
end Shortcuts.Appendix.N32
