import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private theorem check7_0 : sample.check ((8,15),176) entries=true := by decide +kernel
private theorem check7_1 : sample.check ((8,16),158) entries=true := by decide +kernel
private theorem check7_2 : sample.check ((9,12),100) entries=true := by decide +kernel
private theorem check7_3 : sample.check ((9,13),134) entries=true := by decide +kernel
private theorem check7_4 : sample.check ((9,14),146) entries=true := by decide +kernel
private theorem check7_5 : sample.check ((9,15),149) entries=true := by decide +kernel
private theorem check7_6 : sample.check ((9,16),128) entries=true := by decide +kernel
private theorem check7_7 : sample.check ((10,13),88) entries=true := by decide +kernel
private theorem check7_8 : sample.check ((10,14),113) entries=true := by decide +kernel
private theorem check7_9 : sample.check ((10,15),114) entries=true := by decide +kernel
private theorem check7_10 : sample.check ((10,16),104) entries=true := by decide +kernel
private theorem check7_11 : sample.check ((11,15),86) entries=true := by decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,15),176) entries && (sample.check ((8,16),158) entries && (sample.check ((9,12),100) entries && (sample.check ((9,13),134) entries && (sample.check ((9,14),146) entries && (sample.check ((9,15),149) entries && (sample.check ((9,16),128) entries && (sample.check ((10,13),88) entries && (sample.check ((10,14),113) entries && (sample.check ((10,15),114) entries && (sample.check ((10,16),104) entries && (sample.check ((11,15),86) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N17
