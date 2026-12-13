import Appendix.RC36Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N36
open Cert
private def cols9_0 : List Nat := columnHints% 36 8 22
private theorem check9_0 : sample.check ((8,22),2521) entries=true := by
  apply check_from_cache sample ((8,22),2521) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 36 8 23
private theorem check9_1 : sample.check ((8,23),2632) entries=true := by
  apply check_from_cache sample ((8,23),2632) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 36 8 24
private theorem check9_2 : sample.check ((8,24),2740) entries=true := by
  apply check_from_cache sample ((8,24),2740) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 36 8 25
private theorem check9_3 : sample.check ((8,25),2816) entries=true := by
  apply check_from_cache sample ((8,25),2816) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 36 8 26
private theorem check9_4 : sample.check ((8,26),2886) entries=true := by
  apply check_from_cache sample ((8,26),2886) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 36 8 27
private theorem check9_5 : sample.check ((8,27),2922) entries=true := by
  apply check_from_cache sample ((8,27),2922) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 36 8 28
private theorem check9_6 : sample.check ((8,28),2949) entries=true := by
  apply check_from_cache sample ((8,28),2949) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 36 8 29
private theorem check9_7 : sample.check ((8,29),2940) entries=true := by
  apply check_from_cache sample ((8,29),2940) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 36 8 30
private theorem check9_8 : sample.check ((8,30),2919) entries=true := by
  apply check_from_cache sample ((8,30),2919) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 36 8 31
private theorem check9_9 : sample.check ((8,31),2860) entries=true := by
  apply check_from_cache sample ((8,31),2860) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 36 8 32
private theorem check9_10 : sample.check ((8,32),2786) entries=true := by
  apply check_from_cache sample ((8,32),2786) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 36 8 33
private theorem check9_11 : sample.check ((8,33),2672) entries=true := by
  apply check_from_cache sample ((8,33),2672) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,22),2521) entries && (sample.check ((8,23),2632) entries && (sample.check ((8,24),2740) entries && (sample.check ((8,25),2816) entries && (sample.check ((8,26),2886) entries && (sample.check ((8,27),2922) entries && (sample.check ((8,28),2949) entries && (sample.check ((8,29),2940) entries && (sample.check ((8,30),2919) entries && (sample.check ((8,31),2860) entries && (sample.check ((8,32),2786) entries && (sample.check ((8,33),2672) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N36
