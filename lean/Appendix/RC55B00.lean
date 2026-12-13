import Appendix.RC55Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N55
open Cert
private theorem check0_0 : sample.check ((7,41),10568) entries=true := by decide +kernel
private theorem check0_1 : sample.check ((7,42),10608) entries=true := by decide +kernel
private theorem check0_2 : sample.check ((7,43),10636) entries=true := by decide +kernel
private theorem check0_3 : sample.check ((7,44),10614) entries=true := by decide +kernel
private theorem check0_4 : sample.check ((7,45),10577) entries=true := by decide +kernel
private theorem check0_5 : sample.check ((8,40),10600) entries=true := by decide +kernel
private theorem check0_6 : sample.check ((8,41),10672) entries=true := by decide +kernel
private def cols0_7 : List Nat := columnHints% 55 8 42
private theorem check0_7 : sample.check ((8,42),10733) entries=true := by
  apply check_from_cache sample ((8,42),10733) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check0_8 : sample.check ((8,43),10744) entries=true := by decide +kernel
private def cols0_9 : List Nat := columnHints% 55 8 44
private theorem check0_9 : sample.check ((8,44),10741) entries=true := by
  apply check_from_cache sample ((8,44),10741) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check0_10 : sample.check ((8,45),10686) entries=true := by decide +kernel
private theorem check0_11 : sample.check ((8,46),10614) entries=true := by decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,41),10568) entries && (sample.check ((7,42),10608) entries && (sample.check ((7,43),10636) entries && (sample.check ((7,44),10614) entries && (sample.check ((7,45),10577) entries && (sample.check ((8,40),10600) entries && (sample.check ((8,41),10672) entries && (sample.check ((8,42),10733) entries && (sample.check ((8,43),10744) entries && (sample.check ((8,44),10741) entries && (sample.check ((8,45),10686) entries && (sample.check ((8,46),10614) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N55
