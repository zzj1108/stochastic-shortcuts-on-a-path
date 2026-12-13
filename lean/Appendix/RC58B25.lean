import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private theorem check25_0 : sample.check ((17,53),11293) entries=true := by decide +kernel
private theorem check25_1 : sample.check ((17,54),10956) entries=true := by decide +kernel
private theorem check25_2 : sample.check ((18,39),10880) entries=true := by decide +kernel
private theorem check25_3 : sample.check ((18,40),11167) entries=true := by decide +kernel
private theorem check25_4 : sample.check ((18,41),11396) entries=true := by decide +kernel
private def cols25_5 : List Nat := columnHints% 58 18 42
private theorem check25_5 : sample.check ((18,42),11612) entries=true := by
  apply check_from_cache sample ((18,42),11612) cols25_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_6 : List Nat := columnHints% 58 18 43
private theorem check25_6 : sample.check ((18,43),11768) entries=true := by
  apply check_from_cache sample ((18,43),11768) cols25_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_7 : List Nat := columnHints% 58 18 44
private theorem check25_7 : sample.check ((18,44),11908) entries=true := by
  apply check_from_cache sample ((18,44),11908) cols25_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_8 : List Nat := columnHints% 58 18 45
private theorem check25_8 : sample.check ((18,45),11986) entries=true := by
  apply check_from_cache sample ((18,45),11986) cols25_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_9 : List Nat := columnHints% 58 18 46
private theorem check25_9 : sample.check ((18,46),12045) entries=true := by
  apply check_from_cache sample ((18,46),12045) cols25_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_10 : List Nat := columnHints% 58 18 47
private theorem check25_10 : sample.check ((18,47),12040) entries=true := by
  apply check_from_cache sample ((18,47),12040) cols25_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_11 : List Nat := columnHints% 58 18 48
private theorem check25_11 : sample.check ((18,48),12013) entries=true := by
  apply check_from_cache sample ((18,48),12013) cols25_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block25 : group25.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,53),11293) entries && (sample.check ((17,54),10956) entries && (sample.check ((18,39),10880) entries && (sample.check ((18,40),11167) entries && (sample.check ((18,41),11396) entries && (sample.check ((18,42),11612) entries && (sample.check ((18,43),11768) entries && (sample.check ((18,44),11908) entries && (sample.check ((18,45),11986) entries && (sample.check ((18,46),12045) entries && (sample.check ((18,47),12040) entries && (sample.check ((18,48),12013) entries && (true)))))))))))))=true
  simp only [check25_0,check25_1,check25_2,check25_3,check25_4,check25_5,check25_6,check25_7,check25_8,check25_9,check25_10,check25_11,Bool.true_and]
end Shortcuts.Appendix.N58
