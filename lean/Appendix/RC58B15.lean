import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols15_0 : List Nat := columnHints% 58 11 52
private theorem check15_0 : sample.check ((11,52),12000) entries=true := by
  apply check_from_cache sample ((11,52),12000) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 58 11 53
private theorem check15_1 : sample.check ((11,53),11730) entries=true := by
  apply check_from_cache sample ((11,53),11730) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 58 11 54
private theorem check15_2 : sample.check ((11,54),11396) entries=true := by
  apply check_from_cache sample ((11,54),11396) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 58 11 55
private theorem check15_3 : sample.check ((11,55),11033) entries=true := by
  apply check_from_cache sample ((11,55),11033) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 58 12 35
private theorem check15_4 : sample.check ((12,35),10868) entries=true := by
  apply check_from_cache sample ((12,35),10868) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 58 12 36
private theorem check15_5 : sample.check ((12,36),11198) entries=true := by
  apply check_from_cache sample ((12,36),11198) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 58 12 37
private theorem check15_6 : sample.check ((12,37),11480) entries=true := by
  apply check_from_cache sample ((12,37),11480) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 58 12 38
private theorem check15_7 : sample.check ((12,38),11758) entries=true := by
  apply check_from_cache sample ((12,38),11758) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 58 12 39
private theorem check15_8 : sample.check ((12,39),11986) entries=true := by
  apply check_from_cache sample ((12,39),11986) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 58 12 40
private theorem check15_9 : sample.check ((12,40),12207) entries=true := by
  apply check_from_cache sample ((12,40),12207) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 58 12 41
private theorem check15_10 : sample.check ((12,41),12376) entries=true := by
  apply check_from_cache sample ((12,41),12376) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 58 12 42
private theorem check15_11 : sample.check ((12,42),12535) entries=true := by
  apply check_from_cache sample ((12,42),12535) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,52),12000) entries && (sample.check ((11,53),11730) entries && (sample.check ((11,54),11396) entries && (sample.check ((11,55),11033) entries && (sample.check ((12,35),10868) entries && (sample.check ((12,36),11198) entries && (sample.check ((12,37),11480) entries && (sample.check ((12,38),11758) entries && (sample.check ((12,39),11986) entries && (sample.check ((12,40),12207) entries && (sample.check ((12,41),12376) entries && (sample.check ((12,42),12535) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N58
