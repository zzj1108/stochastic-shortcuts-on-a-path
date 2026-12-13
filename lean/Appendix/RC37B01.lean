import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols1_0 : List Nat := columnHints% 37 1 27
private theorem check1_0 : sample.check ((1,27),2734) entries=true := by
  apply check_from_cache sample ((1,27),2734) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 37 1 28
private theorem check1_1 : sample.check ((1,28),2756) entries=true := by
  apply check_from_cache sample ((1,28),2756) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 37 1 29
private theorem check1_2 : sample.check ((1,29),2772) entries=true := by
  apply check_from_cache sample ((1,29),2772) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 37 1 30
private theorem check1_3 : sample.check ((1,30),2758) entries=true := by
  apply check_from_cache sample ((1,30),2758) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 37 1 31
private theorem check1_4 : sample.check ((1,31),2735) entries=true := by
  apply check_from_cache sample ((1,31),2735) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 37 1 32
private theorem check1_5 : sample.check ((1,32),2680) entries=true := by
  apply check_from_cache sample ((1,32),2680) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 37 1 33
private theorem check1_6 : sample.check ((1,33),2613) entries=true := by
  apply check_from_cache sample ((1,33),2613) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 37 1 34
private theorem check1_7 : sample.check ((1,34),2512) entries=true := by
  apply check_from_cache sample ((1,34),2512) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 37 2 22
private theorem check1_8 : sample.check ((2,22),2517) entries=true := by
  apply check_from_cache sample ((2,22),2517) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 37 2 23
private theorem check1_9 : sample.check ((2,23),2610) entries=true := by
  apply check_from_cache sample ((2,23),2610) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 37 2 24
private theorem check1_10 : sample.check ((2,24),2704) entries=true := by
  apply check_from_cache sample ((2,24),2704) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 37 2 25
private theorem check1_11 : sample.check ((2,25),2772) entries=true := by
  apply check_from_cache sample ((2,25),2772) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,27),2734) entries && (sample.check ((1,28),2756) entries && (sample.check ((1,29),2772) entries && (sample.check ((1,30),2758) entries && (sample.check ((1,31),2735) entries && (sample.check ((1,32),2680) entries && (sample.check ((1,33),2613) entries && (sample.check ((1,34),2512) entries && (sample.check ((2,22),2517) entries && (sample.check ((2,23),2610) entries && (sample.check ((2,24),2704) entries && (sample.check ((2,25),2772) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N37
