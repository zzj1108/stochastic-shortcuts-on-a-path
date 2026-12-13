import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols25_0 : List Nat := columnHints% 54 16 39
private theorem check25_0 : sample.check ((16,39),9460) entries=true := by
  apply check_from_cache sample ((16,39),9460) cols25_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_1 : List Nat := columnHints% 54 16 40
private theorem check25_1 : sample.check ((16,40),9610) entries=true := by
  apply check_from_cache sample ((16,40),9610) cols25_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_2 : List Nat := columnHints% 54 16 41
private theorem check25_2 : sample.check ((16,41),9704) entries=true := by
  apply check_from_cache sample ((16,41),9704) cols25_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_3 : List Nat := columnHints% 54 16 42
private theorem check25_3 : sample.check ((16,42),9782) entries=true := by
  apply check_from_cache sample ((16,42),9782) cols25_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_4 : List Nat := columnHints% 54 16 43
private theorem check25_4 : sample.check ((16,43),9802) entries=true := by
  apply check_from_cache sample ((16,43),9802) cols25_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_5 : List Nat := columnHints% 54 16 44
private theorem check25_5 : sample.check ((16,44),9803) entries=true := by
  apply check_from_cache sample ((16,44),9803) cols25_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_6 : List Nat := columnHints% 54 16 45
private theorem check25_6 : sample.check ((16,45),9744) entries=true := by
  apply check_from_cache sample ((16,45),9744) cols25_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_7 : List Nat := columnHints% 54 16 46
private theorem check25_7 : sample.check ((16,46),9663) entries=true := by
  apply check_from_cache sample ((16,46),9663) cols25_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_8 : List Nat := columnHints% 54 16 47
private theorem check25_8 : sample.check ((16,47),9520) entries=true := by
  apply check_from_cache sample ((16,47),9520) cols25_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_9 : List Nat := columnHints% 54 16 48
private theorem check25_9 : sample.check ((16,48),9352) entries=true := by
  apply check_from_cache sample ((16,48),9352) cols25_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_10 : List Nat := columnHints% 54 16 49
private theorem check25_10 : sample.check ((16,49),9120) entries=true := by
  apply check_from_cache sample ((16,49),9120) cols25_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols25_11 : List Nat := columnHints% 54 16 50
private theorem check25_11 : sample.check ((16,50),8860) entries=true := by
  apply check_from_cache sample ((16,50),8860) cols25_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block25 : group25.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,39),9460) entries && (sample.check ((16,40),9610) entries && (sample.check ((16,41),9704) entries && (sample.check ((16,42),9782) entries && (sample.check ((16,43),9802) entries && (sample.check ((16,44),9803) entries && (sample.check ((16,45),9744) entries && (sample.check ((16,46),9663) entries && (sample.check ((16,47),9520) entries && (sample.check ((16,48),9352) entries && (sample.check ((16,49),9120) entries && (sample.check ((16,50),8860) entries && (true)))))))))))))=true
  simp only [check25_0,check25_1,check25_2,check25_3,check25_4,check25_5,check25_6,check25_7,check25_8,check25_9,check25_10,check25_11,Bool.true_and]
end Shortcuts.Appendix.N54
