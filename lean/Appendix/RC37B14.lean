import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols14_0 : List Nat := columnHints% 37 11 29
private theorem check14_0 : sample.check ((11,29),3052) entries=true := by
  apply check_from_cache sample ((11,29),3052) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 37 11 30
private theorem check14_1 : sample.check ((11,30),3048) entries=true := by
  apply check_from_cache sample ((11,30),3048) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 37 11 31
private theorem check14_2 : sample.check ((11,31),3030) entries=true := by
  apply check_from_cache sample ((11,31),3030) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 37 11 32
private theorem check14_3 : sample.check ((11,32),2970) entries=true := by
  apply check_from_cache sample ((11,32),2970) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 37 11 33
private theorem check14_4 : sample.check ((11,33),2893) entries=true := by
  apply check_from_cache sample ((11,33),2893) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 37 11 34
private theorem check14_5 : sample.check ((11,34),2772) entries=true := by
  apply check_from_cache sample ((11,34),2772) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check14_6 : sample.check ((11,35),2631) entries=true := by decide +kernel
private theorem check14_7 : sample.check ((12,24),2539) entries=true := by decide +kernel
private theorem check14_8 : sample.check ((12,25),2662) entries=true := by decide +kernel
private def cols14_9 : List Nat := columnHints% 37 12 26
private theorem check14_9 : sample.check ((12,26),2778) entries=true := by
  apply check_from_cache sample ((12,26),2778) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 37 12 27
private theorem check14_10 : sample.check ((12,27),2856) entries=true := by
  apply check_from_cache sample ((12,27),2856) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 37 12 28
private theorem check14_11 : sample.check ((12,28),2924) entries=true := by
  apply check_from_cache sample ((12,28),2924) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,29),3052) entries && (sample.check ((11,30),3048) entries && (sample.check ((11,31),3030) entries && (sample.check ((11,32),2970) entries && (sample.check ((11,33),2893) entries && (sample.check ((11,34),2772) entries && (sample.check ((11,35),2631) entries && (sample.check ((12,24),2539) entries && (sample.check ((12,25),2662) entries && (sample.check ((12,26),2778) entries && (sample.check ((12,27),2856) entries && (sample.check ((12,28),2924) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N37
