import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private theorem check25_0 : sample.check ((17,35),6842) entries=true := by decide +kernel
private theorem check25_1 : sample.check ((17,36),7008) entries=true := by decide +kernel
private theorem check25_2 : sample.check ((17,37),7161) entries=true := by decide +kernel
private def cols25_3 : List Nat := columnHints% 50 17 38
private theorem check25_3 : sample.check ((17,38),7260) entries=true := by
  apply check_from_cache sample ((17,38),7260) cols25_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_4 : List Nat := columnHints% 50 17 39
private theorem check25_4 : sample.check ((17,39),7343) entries=true := by
  apply check_from_cache sample ((17,39),7343) cols25_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_5 : List Nat := columnHints% 50 17 40
private theorem check25_5 : sample.check ((17,40),7370) entries=true := by
  apply check_from_cache sample ((17,40),7370) cols25_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_6 : List Nat := columnHints% 50 17 41
private theorem check25_6 : sample.check ((17,41),7378) entries=true := by
  apply check_from_cache sample ((17,41),7378) cols25_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_7 : List Nat := columnHints% 50 17 42
private theorem check25_7 : sample.check ((17,42),7328) entries=true := by
  apply check_from_cache sample ((17,42),7328) cols25_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check25_8 : sample.check ((17,43),7256) entries=true := by decide +kernel
private theorem check25_9 : sample.check ((17,44),7124) entries=true := by decide +kernel
private theorem check25_10 : sample.check ((17,45),6967) entries=true := by decide +kernel
private theorem check25_11 : sample.check ((17,46),6748) entries=true := by decide +kernel
theorem block25 : group25.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,35),6842) entries && (sample.check ((17,36),7008) entries && (sample.check ((17,37),7161) entries && (sample.check ((17,38),7260) entries && (sample.check ((17,39),7343) entries && (sample.check ((17,40),7370) entries && (sample.check ((17,41),7378) entries && (sample.check ((17,42),7328) entries && (sample.check ((17,43),7256) entries && (sample.check ((17,44),7124) entries && (sample.check ((17,45),6967) entries && (sample.check ((17,46),6748) entries && (true)))))))))))))=true
  simp only [check25_0,check25_1,check25_2,check25_3,check25_4,check25_5,check25_6,check25_7,check25_8,check25_9,check25_10,check25_11,Bool.true_and]
end Shortcuts.Appendix.N50
