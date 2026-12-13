import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols14_0 : List Nat := columnHints% 53 12 33
private theorem check14_0 : sample.check ((12,33),8410) entries=true := by
  apply check_from_cache sample ((12,33),8410) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 53 12 34
private theorem check14_1 : sample.check ((12,34),8672) entries=true := by
  apply check_from_cache sample ((12,34),8672) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 53 12 35
private theorem check14_2 : sample.check ((12,35),8888) entries=true := by
  apply check_from_cache sample ((12,35),8888) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 53 12 36
private theorem check14_3 : sample.check ((12,36),9098) entries=true := by
  apply check_from_cache sample ((12,36),9098) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 53 12 37
private theorem check14_4 : sample.check ((12,37),9260) entries=true := by
  apply check_from_cache sample ((12,37),9260) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 53 12 38
private theorem check14_5 : sample.check ((12,38),9413) entries=true := by
  apply check_from_cache sample ((12,38),9413) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 53 12 39
private theorem check14_6 : sample.check ((12,39),9516) entries=true := by
  apply check_from_cache sample ((12,39),9516) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 53 12 40
private theorem check14_7 : sample.check ((12,40),9607) entries=true := by
  apply check_from_cache sample ((12,40),9607) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 53 12 41
private theorem check14_8 : sample.check ((12,41),9646) entries=true := by
  apply check_from_cache sample ((12,41),9646) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 53 12 42
private theorem check14_9 : sample.check ((12,42),9670) entries=true := by
  apply check_from_cache sample ((12,42),9670) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 53 12 43
private theorem check14_10 : sample.check ((12,43),9640) entries=true := by
  apply check_from_cache sample ((12,43),9640) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 53 12 44
private theorem check14_11 : sample.check ((12,44),9592) entries=true := by
  apply check_from_cache sample ((12,44),9592) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,33),8410) entries && (sample.check ((12,34),8672) entries && (sample.check ((12,35),8888) entries && (sample.check ((12,36),9098) entries && (sample.check ((12,37),9260) entries && (sample.check ((12,38),9413) entries && (sample.check ((12,39),9516) entries && (sample.check ((12,40),9607) entries && (sample.check ((12,41),9646) entries && (sample.check ((12,42),9670) entries && (sample.check ((12,43),9640) entries && (sample.check ((12,44),9592) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N53
