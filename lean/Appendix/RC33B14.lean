import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private theorem check14_0 : sample.check ((12,22),1685) entries=true := by decide +kernel
private theorem check14_1 : sample.check ((12,23),1780) entries=true := by decide +kernel
private theorem check14_2 : sample.check ((12,24),1867) entries=true := by decide +kernel
private theorem check14_3 : sample.check ((12,25),1918) entries=true := by decide +kernel
private def cols14_4 : List Nat := columnHints% 33 12 26
private theorem check14_4 : sample.check ((12,26),1958) entries=true := by
  apply check_from_cache sample ((12,26),1958) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 33 12 27
private theorem check14_5 : sample.check ((12,27),1960) entries=true := by
  apply check_from_cache sample ((12,27),1960) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_6 : sample.check ((12,28),1948) entries=true := by decide +kernel
private theorem check14_7 : sample.check ((12,29),1896) entries=true := by decide +kernel
private theorem check14_8 : sample.check ((12,30),1827) entries=true := by decide +kernel
private theorem check14_9 : sample.check ((12,31),1716) entries=true := by decide +kernel
private theorem check14_10 : sample.check ((13,23),1658) entries=true := by decide +kernel
private theorem check14_11 : sample.check ((13,24),1740) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,22),1685) entries && (sample.check ((12,23),1780) entries && (sample.check ((12,24),1867) entries && (sample.check ((12,25),1918) entries && (sample.check ((12,26),1958) entries && (sample.check ((12,27),1960) entries && (sample.check ((12,28),1948) entries && (sample.check ((12,29),1896) entries && (sample.check ((12,30),1827) entries && (sample.check ((12,31),1716) entries && (sample.check ((13,23),1658) entries && (sample.check ((13,24),1740) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N33
