import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols22_0 : List Nat := columnHints% 40 15 32
private theorem check22_0 : sample.check ((15,32),3504) entries=true := by
  apply check_from_cache sample ((15,32),3504) cols22_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_1 : List Nat := columnHints% 40 15 33
private theorem check22_1 : sample.check ((15,33),3516) entries=true := by
  apply check_from_cache sample ((15,33),3516) cols22_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check22_2 : sample.check ((15,34),3480) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((15,35),3425) entries=true := by decide +kernel
private theorem check22_4 : sample.check ((15,36),3320) entries=true := by decide +kernel
private theorem check22_5 : sample.check ((15,37),3193) entries=true := by decide +kernel
private theorem check22_6 : sample.check ((15,38),3014) entries=true := by decide +kernel
private theorem check22_7 : sample.check ((16,28),2999) entries=true := by decide +kernel
private theorem check22_8 : sample.check ((16,29),3124) entries=true := by decide +kernel
private theorem check22_9 : sample.check ((16,30),3237) entries=true := by decide +kernel
private theorem check22_10 : sample.check ((16,31),3304) entries=true := by decide +kernel
private theorem check22_11 : sample.check ((16,32),3356) entries=true := by decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,32),3504) entries && (sample.check ((15,33),3516) entries && (sample.check ((15,34),3480) entries && (sample.check ((15,35),3425) entries && (sample.check ((15,36),3320) entries && (sample.check ((15,37),3193) entries && (sample.check ((15,38),3014) entries && (sample.check ((16,28),2999) entries && (sample.check ((16,29),3124) entries && (sample.check ((16,30),3237) entries && (sample.check ((16,31),3304) entries && (sample.check ((16,32),3356) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N40
