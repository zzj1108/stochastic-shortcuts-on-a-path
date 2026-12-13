import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols13_0 : List Nat := columnHints% 48 11 42
private theorem check13_0 : sample.check ((11,42),6850) entries=true := by
  apply check_from_cache sample ((11,42),6850) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 48 11 43
private theorem check13_1 : sample.check ((11,43),6700) entries=true := by
  apply check_from_cache sample ((11,43),6700) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 48 11 44
private theorem check13_2 : sample.check ((11,44),6496) entries=true := by
  apply check_from_cache sample ((11,44),6496) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 48 11 45
private theorem check13_3 : sample.check ((11,45),6268) entries=true := by
  apply check_from_cache sample ((11,45),6268) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_4 : sample.check ((12,30),6102) entries=true := by decide +kernel
private def cols13_5 : List Nat := columnHints% 48 12 31
private theorem check13_5 : sample.check ((12,31),6306) entries=true := by
  apply check_from_cache sample ((12,31),6306) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 48 12 32
private theorem check13_6 : sample.check ((12,32),6505) entries=true := by
  apply check_from_cache sample ((12,32),6505) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 48 12 33
private theorem check13_7 : sample.check ((12,33),6660) entries=true := by
  apply check_from_cache sample ((12,33),6660) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 48 12 34
private theorem check13_8 : sample.check ((12,34),6807) entries=true := by
  apply check_from_cache sample ((12,34),6807) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 48 12 35
private theorem check13_9 : sample.check ((12,35),6908) entries=true := by
  apply check_from_cache sample ((12,35),6908) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 48 12 36
private theorem check13_10 : sample.check ((12,36),6998) entries=true := by
  apply check_from_cache sample ((12,36),6998) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 48 12 37
private theorem check13_11 : sample.check ((12,37),7040) entries=true := by
  apply check_from_cache sample ((12,37),7040) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,42),6850) entries && (sample.check ((11,43),6700) entries && (sample.check ((11,44),6496) entries && (sample.check ((11,45),6268) entries && (sample.check ((12,30),6102) entries && (sample.check ((12,31),6306) entries && (sample.check ((12,32),6505) entries && (sample.check ((12,33),6660) entries && (sample.check ((12,34),6807) entries && (sample.check ((12,35),6908) entries && (sample.check ((12,36),6998) entries && (sample.check ((12,37),7040) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N48
