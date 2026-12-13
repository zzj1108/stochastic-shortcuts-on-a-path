import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols4_0 : List Nat := columnHints% 37 3 35
private theorem check4_0 : sample.check ((3,35),2613) entries=true := by
  apply check_from_cache sample ((3,35),2613) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 37 3 36
private theorem check4_1 : sample.check ((3,36),2448) entries=true := by
  apply check_from_cache sample ((3,36),2448) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 37 4 21
private theorem check4_2 : sample.check ((4,21),2568) entries=true := by
  apply check_from_cache sample ((4,21),2568) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 37 4 22
private theorem check4_3 : sample.check ((4,22),2695) entries=true := by
  apply check_from_cache sample ((4,22),2695) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 37 4 23
private theorem check4_4 : sample.check ((4,23),2796) entries=true := by
  apply check_from_cache sample ((4,23),2796) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 37 4 24
private theorem check4_5 : sample.check ((4,24),2897) entries=true := by
  apply check_from_cache sample ((4,24),2897) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 37 4 25
private theorem check4_6 : sample.check ((4,25),2970) entries=true := by
  apply check_from_cache sample ((4,25),2970) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 37 4 26
private theorem check4_7 : sample.check ((4,26),3040) entries=true := by
  apply check_from_cache sample ((4,26),3040) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 37 4 27
private theorem check4_8 : sample.check ((4,27),3080) entries=true := by
  apply check_from_cache sample ((4,27),3080) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 37 4 28
private theorem check4_9 : sample.check ((4,28),3114) entries=true := by
  apply check_from_cache sample ((4,28),3114) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 37 4 29
private theorem check4_10 : sample.check ((4,29),3116) entries=true := by
  apply check_from_cache sample ((4,29),3116) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 37 4 30
private theorem check4_11 : sample.check ((4,30),3109) entries=true := by
  apply check_from_cache sample ((4,30),3109) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,35),2613) entries && (sample.check ((3,36),2448) entries && (sample.check ((4,21),2568) entries && (sample.check ((4,22),2695) entries && (sample.check ((4,23),2796) entries && (sample.check ((4,24),2897) entries && (sample.check ((4,25),2970) entries && (sample.check ((4,26),3040) entries && (sample.check ((4,27),3080) entries && (sample.check ((4,28),3114) entries && (sample.check ((4,29),3116) entries && (sample.check ((4,30),3109) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N37
