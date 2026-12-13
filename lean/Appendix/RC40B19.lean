import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols19_0 : List Nat := columnHints% 40 12 38
private theorem check19_0 : sample.check ((12,38),3316) entries=true := by
  apply check_from_cache sample ((12,38),3316) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_1 : sample.check ((12,39),3094) entries=true := by decide +kernel
private theorem check19_2 : sample.check ((13,25),3065) entries=true := by decide +kernel
private def cols19_3 : List Nat := columnHints% 40 13 26
private theorem check19_3 : sample.check ((13,26),3232) entries=true := by
  apply check_from_cache sample ((13,26),3232) cols19_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_4 : List Nat := columnHints% 40 13 27
private theorem check19_4 : sample.check ((13,27),3393) entries=true := by
  apply check_from_cache sample ((13,27),3393) cols19_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_5 : List Nat := columnHints% 40 13 28
private theorem check19_5 : sample.check ((13,28),3514) entries=true := by
  apply check_from_cache sample ((13,28),3514) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 40 13 29
private theorem check19_6 : sample.check ((13,29),3626) entries=true := by
  apply check_from_cache sample ((13,29),3626) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_7 : List Nat := columnHints% 40 13 30
private theorem check19_7 : sample.check ((13,30),3696) entries=true := by
  apply check_from_cache sample ((13,30),3696) cols19_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_8 : List Nat := columnHints% 40 13 31
private theorem check19_8 : sample.check ((13,31),3754) entries=true := by
  apply check_from_cache sample ((13,31),3754) cols19_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_9 : List Nat := columnHints% 40 13 32
private theorem check19_9 : sample.check ((13,32),3768) entries=true := by
  apply check_from_cache sample ((13,32),3768) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 40 13 33
private theorem check19_10 : sample.check ((13,33),3767) entries=true := by
  apply check_from_cache sample ((13,33),3767) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 40 13 34
private theorem check19_11 : sample.check ((13,34),3720) entries=true := by
  apply check_from_cache sample ((13,34),3720) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,38),3316) entries && (sample.check ((12,39),3094) entries && (sample.check ((13,25),3065) entries && (sample.check ((13,26),3232) entries && (sample.check ((13,27),3393) entries && (sample.check ((13,28),3514) entries && (sample.check ((13,29),3626) entries && (sample.check ((13,30),3696) entries && (sample.check ((13,31),3754) entries && (sample.check ((13,32),3768) entries && (sample.check ((13,33),3767) entries && (sample.check ((13,34),3720) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N40
