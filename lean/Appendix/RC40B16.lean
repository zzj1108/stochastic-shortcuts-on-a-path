import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols16_0 : List Nat := columnHints% 40 10 35
private theorem check16_0 : sample.check ((10,35),3872) entries=true := by
  apply check_from_cache sample ((10,35),3872) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 40 10 36
private theorem check16_1 : sample.check ((10,36),3766) entries=true := by
  apply check_from_cache sample ((10,36),3766) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 40 10 37
private theorem check16_2 : sample.check ((10,37),3614) entries=true := by
  apply check_from_cache sample ((10,37),3614) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 40 10 38
private theorem check16_3 : sample.check ((10,38),3441) entries=true := by
  apply check_from_cache sample ((10,38),3441) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 40 10 39
private theorem check16_4 : sample.check ((10,39),3220) entries=true := by
  apply check_from_cache sample ((10,39),3220) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_5 : sample.check ((11,23),2999) entries=true := by decide +kernel
private def cols16_6 : List Nat := columnHints% 40 11 24
private theorem check16_6 : sample.check ((11,24),3184) entries=true := by
  apply check_from_cache sample ((11,24),3184) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 40 11 25
private theorem check16_7 : sample.check ((11,25),3367) entries=true := by
  apply check_from_cache sample ((11,25),3367) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 40 11 26
private theorem check16_8 : sample.check ((11,26),3514) entries=true := by
  apply check_from_cache sample ((11,26),3514) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 40 11 27
private theorem check16_9 : sample.check ((11,27),3656) entries=true := by
  apply check_from_cache sample ((11,27),3656) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 40 11 28
private theorem check16_10 : sample.check ((11,28),3760) entries=true := by
  apply check_from_cache sample ((11,28),3760) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 40 11 29
private theorem check16_11 : sample.check ((11,29),3856) entries=true := by
  apply check_from_cache sample ((11,29),3856) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,35),3872) entries && (sample.check ((10,36),3766) entries && (sample.check ((10,37),3614) entries && (sample.check ((10,38),3441) entries && (sample.check ((10,39),3220) entries && (sample.check ((11,23),2999) entries && (sample.check ((11,24),3184) entries && (sample.check ((11,25),3367) entries && (sample.check ((11,26),3514) entries && (sample.check ((11,27),3656) entries && (sample.check ((11,28),3760) entries && (sample.check ((11,29),3856) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N40
