import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols10_0 : List Nat := columnHints% 25 9 22
private theorem check10_0 : sample.check ((9,22),790) entries=true := by
  apply check_from_cache sample ((9,22),790) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_1 : sample.check ((9,23),747) entries=true := by decide +kernel
private theorem check10_2 : sample.check ((9,24),672) entries=true := by decide +kernel
private theorem check10_3 : sample.check ((10,16),576) entries=true := by decide +kernel
private theorem check10_4 : sample.check ((10,17),644) entries=true := by decide +kernel
private theorem check10_5 : sample.check ((10,18),706) entries=true := by decide +kernel
private theorem check10_6 : sample.check ((10,19),740) entries=true := by decide +kernel
private def cols10_7 : List Nat := columnHints% 25 10 20
private theorem check10_7 : sample.check ((10,20),765) entries=true := by
  apply check_from_cache sample ((10,20),765) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_8 : sample.check ((10,21),760) entries=true := by decide +kernel
private theorem check10_9 : sample.check ((10,22),743) entries=true := by decide +kernel
private theorem check10_10 : sample.check ((10,23),694) entries=true := by decide +kernel
private theorem check10_11 : sample.check ((10,24),630) entries=true := by decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,22),790) entries && (sample.check ((9,23),747) entries && (sample.check ((9,24),672) entries && (sample.check ((10,16),576) entries && (sample.check ((10,17),644) entries && (sample.check ((10,18),706) entries && (sample.check ((10,19),740) entries && (sample.check ((10,20),765) entries && (sample.check ((10,21),760) entries && (sample.check ((10,22),743) entries && (sample.check ((10,23),694) entries && (sample.check ((10,24),630) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N25
