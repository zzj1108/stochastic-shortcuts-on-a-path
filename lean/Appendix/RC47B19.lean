import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols19_0 : List Nat := columnHints% 47 15 40
private theorem check19_0 : sample.check ((15,40),6164) entries=true := by
  apply check_from_cache sample ((15,40),6164) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_1 : sample.check ((15,41),6074) entries=true := by decide +kernel
private theorem check19_2 : sample.check ((15,42),5928) entries=true := by decide +kernel
private theorem check19_3 : sample.check ((15,43),5758) entries=true := by decide +kernel
private theorem check19_4 : sample.check ((15,44),5530) entries=true := by decide +kernel
private theorem check19_5 : sample.check ((16,33),5656) entries=true := by decide +kernel
private theorem check19_6 : sample.check ((16,34),5817) entries=true := by decide +kernel
private theorem check19_7 : sample.check ((16,35),5928) entries=true := by decide +kernel
private theorem check19_8 : sample.check ((16,36),6025) entries=true := by decide +kernel
private theorem check19_9 : sample.check ((16,37),6070) entries=true := by decide +kernel
private theorem check19_10 : sample.check ((16,38),6098) entries=true := by decide +kernel
private theorem check19_11 : sample.check ((16,39),6072) entries=true := by decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,40),6164) entries && (sample.check ((15,41),6074) entries && (sample.check ((15,42),5928) entries && (sample.check ((15,43),5758) entries && (sample.check ((15,44),5530) entries && (sample.check ((16,33),5656) entries && (sample.check ((16,34),5817) entries && (sample.check ((16,35),5928) entries && (sample.check ((16,36),6025) entries && (sample.check ((16,37),6070) entries && (sample.check ((16,38),6098) entries && (sample.check ((16,39),6072) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N47
