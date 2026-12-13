import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols16_0 : List Nat := columnHints% 37 13 30
private theorem check16_0 : sample.check ((13,30),2856) entries=true := by
  apply check_from_cache sample ((13,30),2856) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_1 : sample.check ((13,31),2848) entries=true := by decide +kernel
private theorem check16_2 : sample.check ((13,32),2796) entries=true := by decide +kernel
private theorem check16_3 : sample.check ((13,33),2726) entries=true := by decide +kernel
private theorem check16_4 : sample.check ((13,34),2610) entries=true := by decide +kernel
private theorem check16_5 : sample.check ((13,35),2473) entries=true := by decide +kernel
private theorem check16_6 : sample.check ((14,26),2495) entries=true := by decide +kernel
private theorem check16_7 : sample.check ((14,27),2590) entries=true := by decide +kernel
private theorem check16_8 : sample.check ((14,28),2674) entries=true := by decide +kernel
private theorem check16_9 : sample.check ((14,29),2716) entries=true := by decide +kernel
private theorem check16_10 : sample.check ((14,30),2744) entries=true := by decide +kernel
private theorem check16_11 : sample.check ((14,31),2728) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,30),2856) entries && (sample.check ((13,31),2848) entries && (sample.check ((13,32),2796) entries && (sample.check ((13,33),2726) entries && (sample.check ((13,34),2610) entries && (sample.check ((13,35),2473) entries && (sample.check ((14,26),2495) entries && (sample.check ((14,27),2590) entries && (sample.check ((14,28),2674) entries && (sample.check ((14,29),2716) entries && (sample.check ((14,30),2744) entries && (sample.check ((14,31),2728) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N37
