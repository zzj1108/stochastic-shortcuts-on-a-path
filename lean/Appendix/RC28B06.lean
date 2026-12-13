import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private theorem check6_0 : sample.check ((8,25),1216) entries=true := by decide +kernel
private theorem check6_1 : sample.check ((8,26),1150) entries=true := by decide +kernel
private theorem check6_2 : sample.check ((9,19),1128) entries=true := by decide +kernel
private theorem check6_3 : sample.check ((9,20),1180) entries=true := by decide +kernel
private theorem check6_4 : sample.check ((9,21),1225) entries=true := by decide +kernel
private def cols6_5 : List Nat := columnHints% 28 9 22
private theorem check6_5 : sample.check ((9,22),1240) entries=true := by
  apply check_from_cache sample ((9,22),1240) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check6_6 : sample.check ((9,23),1245) entries=true := by decide +kernel
private theorem check6_7 : sample.check ((9,24),1218) entries=true := by decide +kernel
private theorem check6_8 : sample.check ((9,25),1178) entries=true := by decide +kernel
private theorem check6_9 : sample.check ((10,21),1150) entries=true := by decide +kernel
private theorem check6_10 : sample.check ((10,22),1181) entries=true := by decide +kernel
private theorem check6_11 : sample.check ((10,23),1180) entries=true := by decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,25),1216) entries && (sample.check ((8,26),1150) entries && (sample.check ((9,19),1128) entries && (sample.check ((9,20),1180) entries && (sample.check ((9,21),1225) entries && (sample.check ((9,22),1240) entries && (sample.check ((9,23),1245) entries && (sample.check ((9,24),1218) entries && (sample.check ((9,25),1178) entries && (sample.check ((10,21),1150) entries && (sample.check ((10,22),1181) entries && (sample.check ((10,23),1180) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N28
