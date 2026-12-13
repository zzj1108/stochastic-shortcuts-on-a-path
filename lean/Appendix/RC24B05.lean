import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols5_0 : List Nat := columnHints% 24 4 12
private theorem check5_0 : sample.check ((4,12),578) entries=true := by
  apply check_from_cache sample ((4,12),578) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 24 4 13
private theorem check5_1 : sample.check ((4,13),640) entries=true := by
  apply check_from_cache sample ((4,13),640) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 24 4 14
private theorem check5_2 : sample.check ((4,14),704) entries=true := by
  apply check_from_cache sample ((4,14),704) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 24 4 15
private theorem check5_3 : sample.check ((4,15),750) entries=true := by
  apply check_from_cache sample ((4,15),750) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 24 4 16
private theorem check5_4 : sample.check ((4,16),795) entries=true := by
  apply check_from_cache sample ((4,16),795) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 24 4 17
private theorem check5_5 : sample.check ((4,17),820) entries=true := by
  apply check_from_cache sample ((4,17),820) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 24 4 18
private theorem check5_6 : sample.check ((4,18),841) entries=true := by
  apply check_from_cache sample ((4,18),841) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 24 4 19
private theorem check5_7 : sample.check ((4,19),840) entries=true := by
  apply check_from_cache sample ((4,19),840) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 24 4 20
private theorem check5_8 : sample.check ((4,20),832) entries=true := by
  apply check_from_cache sample ((4,20),832) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 24 4 21
private theorem check5_9 : sample.check ((4,21),800) entries=true := by
  apply check_from_cache sample ((4,21),800) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 24 4 22
private theorem check5_10 : sample.check ((4,22),758) entries=true := by
  apply check_from_cache sample ((4,22),758) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 24 4 23
private theorem check5_11 : sample.check ((4,23),690) entries=true := by
  apply check_from_cache sample ((4,23),690) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,12),578) entries && (sample.check ((4,13),640) entries && (sample.check ((4,14),704) entries && (sample.check ((4,15),750) entries && (sample.check ((4,16),795) entries && (sample.check ((4,17),820) entries && (sample.check ((4,18),841) entries && (sample.check ((4,19),840) entries && (sample.check ((4,20),832) entries && (sample.check ((4,21),800) entries && (sample.check ((4,22),758) entries && (sample.check ((4,23),690) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N24
