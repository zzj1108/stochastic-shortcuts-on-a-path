import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private theorem check27_0 : sample.check ((18,46),6589) entries=true := by decide +kernel
private theorem check27_1 : sample.check ((19,36),6496) entries=true := by decide +kernel
private theorem check27_2 : sample.check ((19,37),6672) entries=true := by decide +kernel
private theorem check27_3 : sample.check ((19,38),6792) entries=true := by decide +kernel
private theorem check27_4 : sample.check ((19,39),6895) entries=true := by decide +kernel
private theorem check27_5 : sample.check ((19,40),6940) entries=true := by decide +kernel
private theorem check27_6 : sample.check ((19,41),6965) entries=true := by decide +kernel
private theorem check27_7 : sample.check ((19,42),6930) entries=true := by decide +kernel
private theorem check27_8 : sample.check ((19,43),6872) entries=true := by decide +kernel
private theorem check27_9 : sample.check ((19,44),6752) entries=true := by decide +kernel
private theorem check27_10 : sample.check ((19,45),6606) entries=true := by decide +kernel
private theorem check27_11 : sample.check ((20,38),6536) entries=true := by decide +kernel
theorem block27 : group27.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,46),6589) entries && (sample.check ((19,36),6496) entries && (sample.check ((19,37),6672) entries && (sample.check ((19,38),6792) entries && (sample.check ((19,39),6895) entries && (sample.check ((19,40),6940) entries && (sample.check ((19,41),6965) entries && (sample.check ((19,42),6930) entries && (sample.check ((19,43),6872) entries && (sample.check ((19,44),6752) entries && (sample.check ((19,45),6606) entries && (sample.check ((20,38),6536) entries && (true)))))))))))))=true
  simp only [check27_0,check27_1,check27_2,check27_3,check27_4,check27_5,check27_6,check27_7,check27_8,check27_9,check27_10,check27_11,Bool.true_and]
end Shortcuts.Appendix.N50
