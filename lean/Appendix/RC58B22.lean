import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols22_0 : List Nat := columnHints% 58 15 54
private theorem check22_0 : sample.check ((15,54),11210) entries=true := by
  apply check_from_cache sample ((15,54),11210) cols22_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check22_1 : sample.check ((15,55),10840) entries=true := by decide +kernel
private theorem check22_2 : sample.check ((16,37),10800) entries=true := by decide +kernel
private def cols22_3 : List Nat := columnHints% 58 16 38
private theorem check22_3 : sample.check ((16,38),11125) entries=true := by
  apply check_from_cache sample ((16,38),11125) cols22_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_4 : List Nat := columnHints% 58 16 39
private theorem check22_4 : sample.check ((16,39),11396) entries=true := by
  apply check_from_cache sample ((16,39),11396) cols22_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_5 : List Nat := columnHints% 58 16 40
private theorem check22_5 : sample.check ((16,40),11658) entries=true := by
  apply check_from_cache sample ((16,40),11658) cols22_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_6 : List Nat := columnHints% 58 16 41
private theorem check22_6 : sample.check ((16,41),11864) entries=true := by
  apply check_from_cache sample ((16,41),11864) cols22_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_7 : List Nat := columnHints% 58 16 42
private theorem check22_7 : sample.check ((16,42),12058) entries=true := by
  apply check_from_cache sample ((16,42),12058) cols22_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_8 : List Nat := columnHints% 58 16 43
private theorem check22_8 : sample.check ((16,43),12194) entries=true := by
  apply check_from_cache sample ((16,43),12194) cols22_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_9 : List Nat := columnHints% 58 16 44
private theorem check22_9 : sample.check ((16,44),12315) entries=true := by
  apply check_from_cache sample ((16,44),12315) cols22_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_10 : List Nat := columnHints% 58 16 45
private theorem check22_10 : sample.check ((16,45),12376) entries=true := by
  apply check_from_cache sample ((16,45),12376) cols22_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_11 : List Nat := columnHints% 58 16 46
private theorem check22_11 : sample.check ((16,46),12419) entries=true := by
  apply check_from_cache sample ((16,46),12419) cols22_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,54),11210) entries && (sample.check ((15,55),10840) entries && (sample.check ((16,37),10800) entries && (sample.check ((16,38),11125) entries && (sample.check ((16,39),11396) entries && (sample.check ((16,40),11658) entries && (sample.check ((16,41),11864) entries && (sample.check ((16,42),12058) entries && (sample.check ((16,43),12194) entries && (sample.check ((16,44),12315) entries && (sample.check ((16,45),12376) entries && (sample.check ((16,46),12419) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N58
