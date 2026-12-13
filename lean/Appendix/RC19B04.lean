import Appendix.RC19Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N19
open Cert
private def cols4_0 : List Nat := columnHints% 19 3 17
private theorem check4_0 : sample.check ((3,17),375) entries=true := by
  apply check_from_cache sample ((3,17),375) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 19 3 18
private theorem check4_1 : sample.check ((3,18),336) entries=true := by
  apply check_from_cache sample ((3,18),336) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 19 4 8
private theorem check4_2 : sample.check ((4,8),181) entries=true := by
  apply check_from_cache sample ((4,8),181) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 19 4 9
private theorem check4_3 : sample.check ((4,9),230) entries=true := by
  apply check_from_cache sample ((4,9),230) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 19 4 10
private theorem check4_4 : sample.check ((4,10),282) entries=true := by
  apply check_from_cache sample ((4,10),282) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 19 4 11
private theorem check4_5 : sample.check ((4,11),320) entries=true := by
  apply check_from_cache sample ((4,11),320) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 19 4 12
private theorem check4_6 : sample.check ((4,12),358) entries=true := by
  apply check_from_cache sample ((4,12),358) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 19 4 13
private theorem check4_7 : sample.check ((4,13),380) entries=true := by
  apply check_from_cache sample ((4,13),380) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 19 4 14
private theorem check4_8 : sample.check ((4,14),399) entries=true := by
  apply check_from_cache sample ((4,14),399) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 19 4 15
private theorem check4_9 : sample.check ((4,15),400) entries=true := by
  apply check_from_cache sample ((4,15),400) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 19 4 16
private theorem check4_10 : sample.check ((4,16),395) entries=true := by
  apply check_from_cache sample ((4,16),395) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 19 4 17
private theorem check4_11 : sample.check ((4,17),370) entries=true := by
  apply check_from_cache sample ((4,17),370) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,17),375) entries && (sample.check ((3,18),336) entries && (sample.check ((4,8),181) entries && (sample.check ((4,9),230) entries && (sample.check ((4,10),282) entries && (sample.check ((4,11),320) entries && (sample.check ((4,12),358) entries && (sample.check ((4,13),380) entries && (sample.check ((4,14),399) entries && (sample.check ((4,15),400) entries && (sample.check ((4,16),395) entries && (sample.check ((4,17),370) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N19
