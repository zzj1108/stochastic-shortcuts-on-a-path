import Appendix.RC38Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N38
open Cert
private theorem check0_0 : sample.check ((3,29),3278) entries=true := by decide +kernel
private theorem check0_1 : sample.check ((3,30),3276) entries=true := by decide +kernel
private def cols0_2 : List Nat := columnHints% 38 4 27
private theorem check0_2 : sample.check ((4,27),3300) entries=true := by
  apply check_from_cache sample ((4,27),3300) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 38 4 28
private theorem check0_3 : sample.check ((4,28),3350) entries=true := by
  apply check_from_cache sample ((4,28),3350) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 38 4 29
private theorem check0_4 : sample.check ((4,29),3368) entries=true := by
  apply check_from_cache sample ((4,29),3368) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 38 4 30
private theorem check0_5 : sample.check ((4,30),3378) entries=true := by
  apply check_from_cache sample ((4,30),3378) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 38 4 31
private theorem check0_6 : sample.check ((4,31),3354) entries=true := by
  apply check_from_cache sample ((4,31),3354) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 38 4 32
private theorem check0_7 : sample.check ((4,32),3319) entries=true := by
  apply check_from_cache sample ((4,32),3319) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 38 5 26
private theorem check0_8 : sample.check ((5,26),3300) entries=true := by
  apply check_from_cache sample ((5,26),3300) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 38 5 27
private theorem check0_9 : sample.check ((5,27),3371) entries=true := by
  apply check_from_cache sample ((5,27),3371) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 38 5 28
private theorem check0_10 : sample.check ((5,28),3410) entries=true := by
  apply check_from_cache sample ((5,28),3410) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 38 5 29
private theorem check0_11 : sample.check ((5,29),3442) entries=true := by
  apply check_from_cache sample ((5,29),3442) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,29),3278) entries && (sample.check ((3,30),3276) entries && (sample.check ((4,27),3300) entries && (sample.check ((4,28),3350) entries && (sample.check ((4,29),3368) entries && (sample.check ((4,30),3378) entries && (sample.check ((4,31),3354) entries && (sample.check ((4,32),3319) entries && (sample.check ((5,26),3300) entries && (sample.check ((5,27),3371) entries && (sample.check ((5,28),3410) entries && (sample.check ((5,29),3442) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N38
