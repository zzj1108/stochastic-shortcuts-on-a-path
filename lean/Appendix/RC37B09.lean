import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols9_0 : List Nat := columnHints% 37 7 29
private theorem check9_0 : sample.check ((7,29),3229) entries=true := by
  apply check_from_cache sample ((7,29),3229) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 37 7 30
private theorem check9_1 : sample.check ((7,30),3212) entries=true := by
  apply check_from_cache sample ((7,30),3212) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 37 7 31
private theorem check9_2 : sample.check ((7,31),3183) entries=true := by
  apply check_from_cache sample ((7,31),3183) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 37 7 32
private theorem check9_3 : sample.check ((7,32),3116) entries=true := by
  apply check_from_cache sample ((7,32),3116) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 37 7 33
private theorem check9_4 : sample.check ((7,33),3034) entries=true := by
  apply check_from_cache sample ((7,33),3034) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 37 7 34
private theorem check9_5 : sample.check ((7,34),2912) entries=true := by
  apply check_from_cache sample ((7,34),2912) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 37 7 35
private theorem check9_6 : sample.check ((7,35),2772) entries=true := by
  apply check_from_cache sample ((7,35),2772) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 37 7 36
private theorem check9_7 : sample.check ((7,36),2590) entries=true := by
  apply check_from_cache sample ((7,36),2590) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 37 8 21
private theorem check9_8 : sample.check ((8,21),2518) entries=true := by
  apply check_from_cache sample ((8,21),2518) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 37 8 22
private theorem check9_9 : sample.check ((8,22),2674) entries=true := by
  apply check_from_cache sample ((8,22),2674) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 37 8 23
private theorem check9_10 : sample.check ((8,23),2800) entries=true := by
  apply check_from_cache sample ((8,23),2800) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 37 8 24
private theorem check9_11 : sample.check ((8,24),2924) entries=true := by
  apply check_from_cache sample ((8,24),2924) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,29),3229) entries && (sample.check ((7,30),3212) entries && (sample.check ((7,31),3183) entries && (sample.check ((7,32),3116) entries && (sample.check ((7,33),3034) entries && (sample.check ((7,34),2912) entries && (sample.check ((7,35),2772) entries && (sample.check ((7,36),2590) entries && (sample.check ((8,21),2518) entries && (sample.check ((8,22),2674) entries && (sample.check ((8,23),2800) entries && (sample.check ((8,24),2924) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N37
