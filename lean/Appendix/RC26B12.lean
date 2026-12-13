import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private theorem check12_0 : sample.check ((11,17),625) entries=true := by decide +kernel
private theorem check12_1 : sample.check ((11,18),698) entries=true := by decide +kernel
private theorem check12_2 : sample.check ((11,19),764) entries=true := by decide +kernel
private theorem check12_3 : sample.check ((11,20),800) entries=true := by decide +kernel
private theorem check12_4 : sample.check ((11,21),826) entries=true := by decide +kernel
private theorem check12_5 : sample.check ((11,22),820) entries=true := by decide +kernel
private theorem check12_6 : sample.check ((11,23),801) entries=true := by decide +kernel
private theorem check12_7 : sample.check ((11,24),748) entries=true := by decide +kernel
private theorem check12_8 : sample.check ((11,25),679) entries=true := by decide +kernel
private theorem check12_9 : sample.check ((12,18),605) entries=true := by decide +kernel
private theorem check12_10 : sample.check ((12,19),668) entries=true := by decide +kernel
private theorem check12_11 : sample.check ((12,20),722) entries=true := by decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,17),625) entries && (sample.check ((11,18),698) entries && (sample.check ((11,19),764) entries && (sample.check ((11,20),800) entries && (sample.check ((11,21),826) entries && (sample.check ((11,22),820) entries && (sample.check ((11,23),801) entries && (sample.check ((11,24),748) entries && (sample.check ((11,25),679) entries && (sample.check ((12,18),605) entries && (sample.check ((12,19),668) entries && (sample.check ((12,20),722) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N26
