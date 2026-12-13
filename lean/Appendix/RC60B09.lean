import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols9_0 : List Nat := columnHints% 60 9 53
private theorem check9_0 : sample.check ((9,53),13377) entries=true := by
  apply check_from_cache sample ((9,53),13377) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 60 9 54
private theorem check9_1 : sample.check ((9,54),13112) entries=true := by
  apply check_from_cache sample ((9,54),13112) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 60 9 55
private theorem check9_2 : sample.check ((9,55),12821) entries=true := by
  apply check_from_cache sample ((9,55),12821) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 60 9 56
private theorem check9_3 : sample.check ((9,56),12466) entries=true := by
  apply check_from_cache sample ((9,56),12466) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 60 10 37
private theorem check9_4 : sample.check ((10,37),12454) entries=true := by
  apply check_from_cache sample ((10,37),12454) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 60 10 38
private theorem check9_5 : sample.check ((10,38),12761) entries=true := by
  apply check_from_cache sample ((10,38),12761) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 60 10 39
private theorem check9_6 : sample.check ((10,39),13020) entries=true := by
  apply check_from_cache sample ((10,39),13020) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 60 10 40
private theorem check9_7 : sample.check ((10,40),13275) entries=true := by
  apply check_from_cache sample ((10,40),13275) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 60 10 41
private theorem check9_8 : sample.check ((10,41),13480) entries=true := by
  apply check_from_cache sample ((10,41),13480) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 60 10 42
private theorem check9_9 : sample.check ((10,42),13678) entries=true := by
  apply check_from_cache sample ((10,42),13678) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 60 10 43
private theorem check9_10 : sample.check ((10,43),13824) entries=true := by
  apply check_from_cache sample ((10,43),13824) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 60 10 44
private theorem check9_11 : sample.check ((10,44),13960) entries=true := by
  apply check_from_cache sample ((10,44),13960) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,53),13377) entries && (sample.check ((9,54),13112) entries && (sample.check ((9,55),12821) entries && (sample.check ((9,56),12466) entries && (sample.check ((10,37),12454) entries && (sample.check ((10,38),12761) entries && (sample.check ((10,39),13020) entries && (sample.check ((10,40),13275) entries && (sample.check ((10,41),13480) entries && (sample.check ((10,42),13678) entries && (sample.check ((10,43),13824) entries && (sample.check ((10,44),13960) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N60
