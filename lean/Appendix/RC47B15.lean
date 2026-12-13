import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols15_0 : List Nat := columnHints% 47 12 35
private theorem check15_0 : sample.check ((12,35),6512) entries=true := by
  apply check_from_cache sample ((12,35),6512) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 47 12 36
private theorem check15_1 : sample.check ((12,36),6578) entries=true := by
  apply check_from_cache sample ((12,36),6578) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 47 12 37
private theorem check15_2 : sample.check ((12,37),6596) entries=true := by
  apply check_from_cache sample ((12,37),6596) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 47 12 38
private theorem check15_3 : sample.check ((12,38),6599) entries=true := by
  apply check_from_cache sample ((12,38),6599) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 47 12 39
private theorem check15_4 : sample.check ((12,39),6552) entries=true := by
  apply check_from_cache sample ((12,39),6552) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 47 12 40
private theorem check15_5 : sample.check ((12,40),6487) entries=true := by
  apply check_from_cache sample ((12,40),6487) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 47 12 41
private theorem check15_6 : sample.check ((12,41),6370) entries=true := by
  apply check_from_cache sample ((12,41),6370) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 47 12 42
private theorem check15_7 : sample.check ((12,42),6232) entries=true := by
  apply check_from_cache sample ((12,42),6232) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 47 12 43
private theorem check15_8 : sample.check ((12,43),6040) entries=true := by
  apply check_from_cache sample ((12,43),6040) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 47 12 44
private theorem check15_9 : sample.check ((12,44),5824) entries=true := by
  apply check_from_cache sample ((12,44),5824) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_10 : sample.check ((12,45),5552) entries=true := by decide +kernel
private theorem check15_11 : sample.check ((13,30),5656) entries=true := by decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,35),6512) entries && (sample.check ((12,36),6578) entries && (sample.check ((12,37),6596) entries && (sample.check ((12,38),6599) entries && (sample.check ((12,39),6552) entries && (sample.check ((12,40),6487) entries && (sample.check ((12,41),6370) entries && (sample.check ((12,42),6232) entries && (sample.check ((12,43),6040) entries && (sample.check ((12,44),5824) entries && (sample.check ((12,45),5552) entries && (sample.check ((13,30),5656) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N47
