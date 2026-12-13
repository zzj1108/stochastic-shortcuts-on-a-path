import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols14_0 : List Nat := columnHints% 60 12 53
private theorem check14_0 : sample.check ((12,53),13520) entries=true := by
  apply check_from_cache sample ((12,53),13520) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 60 12 54
private theorem check14_1 : sample.check ((12,54),13268) entries=true := by
  apply check_from_cache sample ((12,54),13268) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 60 12 55
private theorem check14_2 : sample.check ((12,55),12950) entries=true := by
  apply check_from_cache sample ((12,55),12950) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 60 12 56
private theorem check14_3 : sample.check ((12,56),12603) entries=true := by
  apply check_from_cache sample ((12,56),12603) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 60 13 38
private theorem check14_4 : sample.check ((13,38),12584) entries=true := by
  apply check_from_cache sample ((13,38),12584) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 60 13 39
private theorem check14_5 : sample.check ((13,39),12896) entries=true := by
  apply check_from_cache sample ((13,39),12896) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 60 13 40
private theorem check14_6 : sample.check ((13,40),13156) entries=true := by
  apply check_from_cache sample ((13,40),13156) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 60 13 41
private theorem check14_7 : sample.check ((13,41),13409) entries=true := by
  apply check_from_cache sample ((13,41),13409) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 60 13 42
private theorem check14_8 : sample.check ((13,42),13608) entries=true := by
  apply check_from_cache sample ((13,42),13608) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 60 13 43
private theorem check14_9 : sample.check ((13,43),13797) entries=true := by
  apply check_from_cache sample ((13,43),13797) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 60 13 44
private theorem check14_10 : sample.check ((13,44),13930) entries=true := by
  apply check_from_cache sample ((13,44),13930) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 60 13 45
private theorem check14_11 : sample.check ((13,45),14050) entries=true := by
  apply check_from_cache sample ((13,45),14050) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,53),13520) entries && (sample.check ((12,54),13268) entries && (sample.check ((12,55),12950) entries && (sample.check ((12,56),12603) entries && (sample.check ((13,38),12584) entries && (sample.check ((13,39),12896) entries && (sample.check ((13,40),13156) entries && (sample.check ((13,41),13409) entries && (sample.check ((13,42),13608) entries && (sample.check ((13,43),13797) entries && (sample.check ((13,44),13930) entries && (sample.check ((13,45),14050) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N60
