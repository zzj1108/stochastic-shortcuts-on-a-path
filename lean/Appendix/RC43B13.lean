import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols13_0 : List Nat := columnHints% 43 10 36
private theorem check13_0 : sample.check ((10,36),5023) entries=true := by
  apply check_from_cache sample ((10,36),5023) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 43 10 37
private theorem check13_1 : sample.check ((10,37),4940) entries=true := by
  apply check_from_cache sample ((10,37),4940) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 43 10 38
private theorem check13_2 : sample.check ((10,38),4839) entries=true := by
  apply check_from_cache sample ((10,38),4839) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 43 10 39
private theorem check13_3 : sample.check ((10,39),4690) entries=true := by
  apply check_from_cache sample ((10,39),4690) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 43 10 40
private theorem check13_4 : sample.check ((10,40),4520) entries=true := by
  apply check_from_cache sample ((10,40),4520) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 43 10 41
private theorem check13_5 : sample.check ((10,41),4300) entries=true := by
  apply check_from_cache sample ((10,41),4300) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_6 : sample.check ((11,26),4144) entries=true := by decide +kernel
private def cols13_7 : List Nat := columnHints% 43 11 27
private theorem check13_7 : sample.check ((11,27),4343) entries=true := by
  apply check_from_cache sample ((11,27),4343) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 43 11 28
private theorem check13_8 : sample.check ((11,28),4504) entries=true := by
  apply check_from_cache sample ((11,28),4504) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 43 11 29
private theorem check13_9 : sample.check ((11,29),4660) entries=true := by
  apply check_from_cache sample ((11,29),4660) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 43 11 30
private theorem check13_10 : sample.check ((11,30),4776) entries=true := by
  apply check_from_cache sample ((11,30),4776) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 43 11 31
private theorem check13_11 : sample.check ((11,31),4884) entries=true := by
  apply check_from_cache sample ((11,31),4884) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,36),5023) entries && (sample.check ((10,37),4940) entries && (sample.check ((10,38),4839) entries && (sample.check ((10,39),4690) entries && (sample.check ((10,40),4520) entries && (sample.check ((10,41),4300) entries && (sample.check ((11,26),4144) entries && (sample.check ((11,27),4343) entries && (sample.check ((11,28),4504) entries && (sample.check ((11,29),4660) entries && (sample.check ((11,30),4776) entries && (sample.check ((11,31),4884) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N43
