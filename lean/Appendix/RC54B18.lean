import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols18_0 : List Nat := columnHints% 54 12 35
private theorem check18_0 : sample.check ((12,35),9284) entries=true := by
  apply check_from_cache sample ((12,35),9284) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 54 12 36
private theorem check18_1 : sample.check ((12,36),9518) entries=true := by
  apply check_from_cache sample ((12,36),9518) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 54 12 37
private theorem check18_2 : sample.check ((12,37),9704) entries=true := by
  apply check_from_cache sample ((12,37),9704) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 54 12 38
private theorem check18_3 : sample.check ((12,38),9882) entries=true := by
  apply check_from_cache sample ((12,38),9882) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 54 12 39
private theorem check18_4 : sample.check ((12,39),10010) entries=true := by
  apply check_from_cache sample ((12,39),10010) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 54 12 40
private theorem check18_5 : sample.check ((12,40),10127) entries=true := by
  apply check_from_cache sample ((12,40),10127) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 54 12 41
private theorem check18_6 : sample.check ((12,41),10192) entries=true := by
  apply check_from_cache sample ((12,41),10192) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 54 12 42
private theorem check18_7 : sample.check ((12,42),10243) entries=true := by
  apply check_from_cache sample ((12,42),10243) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 54 12 43
private theorem check18_8 : sample.check ((12,43),10240) entries=true := by
  apply check_from_cache sample ((12,43),10240) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 54 12 44
private theorem check18_9 : sample.check ((12,44),10220) entries=true := by
  apply check_from_cache sample ((12,44),10220) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 54 12 45
private theorem check18_10 : sample.check ((12,45),10144) entries=true := by
  apply check_from_cache sample ((12,45),10144) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 54 12 46
private theorem check18_11 : sample.check ((12,46),10048) entries=true := by
  apply check_from_cache sample ((12,46),10048) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,35),9284) entries && (sample.check ((12,36),9518) entries && (sample.check ((12,37),9704) entries && (sample.check ((12,38),9882) entries && (sample.check ((12,39),10010) entries && (sample.check ((12,40),10127) entries && (sample.check ((12,41),10192) entries && (sample.check ((12,42),10243) entries && (sample.check ((12,43),10240) entries && (sample.check ((12,44),10220) entries && (sample.check ((12,45),10144) entries && (sample.check ((12,46),10048) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N54
