import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols13_0 : List Nat := columnHints% 44 8 40
private theorem check13_0 : sample.check ((8,40),5056) entries=true := by
  apply check_from_cache sample ((8,40),5056) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 44 8 41
private theorem check13_1 : sample.check ((8,41),4864) entries=true := by
  apply check_from_cache sample ((8,41),4864) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 44 8 42
private theorem check13_2 : sample.check ((8,42),4650) entries=true := by
  apply check_from_cache sample ((8,42),4650) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 44 8 43
private theorem check13_3 : sample.check ((8,43),4386) entries=true := by
  apply check_from_cache sample ((8,43),4386) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 44 9 24
private theorem check13_4 : sample.check ((9,24),4130) entries=true := by
  apply check_from_cache sample ((9,24),4130) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 44 9 25
private theorem check13_5 : sample.check ((9,25),4362) entries=true := by
  apply check_from_cache sample ((9,25),4362) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 44 9 26
private theorem check13_6 : sample.check ((9,26),4560) entries=true := by
  apply check_from_cache sample ((9,26),4560) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 44 9 27
private theorem check13_7 : sample.check ((9,27),4758) entries=true := by
  apply check_from_cache sample ((9,27),4758) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 44 9 28
private theorem check13_8 : sample.check ((9,28),4920) entries=true := by
  apply check_from_cache sample ((9,28),4920) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 44 9 29
private theorem check13_9 : sample.check ((9,29),5079) entries=true := by
  apply check_from_cache sample ((9,29),5079) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 44 9 30
private theorem check13_10 : sample.check ((9,30),5200) entries=true := by
  apply check_from_cache sample ((9,30),5200) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 44 9 31
private theorem check13_11 : sample.check ((9,31),5315) entries=true := by
  apply check_from_cache sample ((9,31),5315) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,40),5056) entries && (sample.check ((8,41),4864) entries && (sample.check ((8,42),4650) entries && (sample.check ((8,43),4386) entries && (sample.check ((9,24),4130) entries && (sample.check ((9,25),4362) entries && (sample.check ((9,26),4560) entries && (sample.check ((9,27),4758) entries && (sample.check ((9,28),4920) entries && (sample.check ((9,29),5079) entries && (sample.check ((9,30),5200) entries && (sample.check ((9,31),5315) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N44
