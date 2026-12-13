import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols9_0 : List Nat := columnHints% 24 7 22
private theorem check9_0 : sample.check ((7,22),714) entries=true := by
  apply check_from_cache sample ((7,22),714) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 24 7 23
private theorem check9_1 : sample.check ((7,23),652) entries=true := by
  apply check_from_cache sample ((7,23),652) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_2 : sample.check ((8,13),436) entries=true := by decide +kernel
private def cols9_3 : List Nat := columnHints% 24 8 14
private theorem check9_3 : sample.check ((8,14),527) entries=true := by
  apply check_from_cache sample ((8,14),527) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 24 8 15
private theorem check9_4 : sample.check ((8,15),596) entries=true := by
  apply check_from_cache sample ((8,15),596) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 24 8 16
private theorem check9_5 : sample.check ((8,16),662) entries=true := by
  apply check_from_cache sample ((8,16),662) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 24 8 17
private theorem check9_6 : sample.check ((8,17),704) entries=true := by
  apply check_from_cache sample ((8,17),704) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 24 8 18
private theorem check9_7 : sample.check ((8,18),740) entries=true := by
  apply check_from_cache sample ((8,18),740) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 24 8 19
private theorem check9_8 : sample.check ((8,19),750) entries=true := by
  apply check_from_cache sample ((8,19),750) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 24 8 20
private theorem check9_9 : sample.check ((8,20),751) entries=true := by
  apply check_from_cache sample ((8,20),751) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 24 8 21
private theorem check9_10 : sample.check ((8,21),724) entries=true := by
  apply check_from_cache sample ((8,21),724) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 24 8 22
private theorem check9_11 : sample.check ((8,22),685) entries=true := by
  apply check_from_cache sample ((8,22),685) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,22),714) entries && (sample.check ((7,23),652) entries && (sample.check ((8,13),436) entries && (sample.check ((8,14),527) entries && (sample.check ((8,15),596) entries && (sample.check ((8,16),662) entries && (sample.check ((8,17),704) entries && (sample.check ((8,18),740) entries && (sample.check ((8,19),750) entries && (sample.check ((8,20),751) entries && (sample.check ((8,21),724) entries && (sample.check ((8,22),685) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N24
