import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols13_0 : List Nat := columnHints% 57 11 49
private theorem check13_0 : sample.check ((11,49),11817) entries=true := by
  apply check_from_cache sample ((11,49),11817) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 57 11 50
private theorem check13_1 : sample.check ((11,50),11628) entries=true := by
  apply check_from_cache sample ((11,50),11628) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 57 11 51
private theorem check13_2 : sample.check ((11,51),11415) entries=true := by
  apply check_from_cache sample ((11,51),11415) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 57 11 52
private theorem check13_3 : sample.check ((11,52),11140) entries=true := by
  apply check_from_cache sample ((11,52),11140) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 57 11 53
private theorem check13_4 : sample.check ((11,53),10838) entries=true := by
  apply check_from_cache sample ((11,53),10838) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 57 11 54
private theorem check13_5 : sample.check ((11,54),10472) entries=true := by
  apply check_from_cache sample ((11,54),10472) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 57 12 35
private theorem check13_6 : sample.check ((12,35),10472) entries=true := by
  apply check_from_cache sample ((12,35),10472) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 57 12 36
private theorem check13_7 : sample.check ((12,36),10778) entries=true := by
  apply check_from_cache sample ((12,36),10778) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 57 12 37
private theorem check13_8 : sample.check ((12,37),11036) entries=true := by
  apply check_from_cache sample ((12,37),11036) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 57 12 38
private theorem check13_9 : sample.check ((12,38),11289) entries=true := by
  apply check_from_cache sample ((12,38),11289) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 57 12 39
private theorem check13_10 : sample.check ((12,39),11492) entries=true := by
  apply check_from_cache sample ((12,39),11492) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 57 12 40
private theorem check13_11 : sample.check ((12,40),11687) entries=true := by
  apply check_from_cache sample ((12,40),11687) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,49),11817) entries && (sample.check ((11,50),11628) entries && (sample.check ((11,51),11415) entries && (sample.check ((11,52),11140) entries && (sample.check ((11,53),10838) entries && (sample.check ((11,54),10472) entries && (sample.check ((12,35),10472) entries && (sample.check ((12,36),10778) entries && (sample.check ((12,37),11036) entries && (sample.check ((12,38),11289) entries && (sample.check ((12,39),11492) entries && (sample.check ((12,40),11687) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N57
