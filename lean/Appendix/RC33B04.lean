import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols4_0 : List Nat := columnHints% 33 3 28
private theorem check4_0 : sample.check ((3,28),2108) entries=true := by
  apply check_from_cache sample ((3,28),2108) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 33 3 29
private theorem check4_1 : sample.check ((3,29),2058) entries=true := by
  apply check_from_cache sample ((3,29),2058) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 33 3 30
private theorem check4_2 : sample.check ((3,30),1976) entries=true := by
  apply check_from_cache sample ((3,30),1976) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 33 3 31
private theorem check4_3 : sample.check ((3,31),1880) entries=true := by
  apply check_from_cache sample ((3,31),1880) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 33 3 32
private theorem check4_4 : sample.check ((3,32),1750) entries=true := by
  apply check_from_cache sample ((3,32),1750) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 33 4 17
private theorem check4_5 : sample.check ((4,17),1630) entries=true := by
  apply check_from_cache sample ((4,17),1630) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 33 4 18
private theorem check4_6 : sample.check ((4,18),1750) entries=true := by
  apply check_from_cache sample ((4,18),1750) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 33 4 19
private theorem check4_7 : sample.check ((4,19),1848) entries=true := by
  apply check_from_cache sample ((4,19),1848) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 33 4 20
private theorem check4_8 : sample.check ((4,20),1948) entries=true := by
  apply check_from_cache sample ((4,20),1948) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 33 4 21
private theorem check4_9 : sample.check ((4,21),2024) entries=true := by
  apply check_from_cache sample ((4,21),2024) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 33 4 22
private theorem check4_10 : sample.check ((4,22),2099) entries=true := by
  apply check_from_cache sample ((4,22),2099) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 33 4 23
private theorem check4_11 : sample.check ((4,23),2148) entries=true := by
  apply check_from_cache sample ((4,23),2148) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,28),2108) entries && (sample.check ((3,29),2058) entries && (sample.check ((3,30),1976) entries && (sample.check ((3,31),1880) entries && (sample.check ((3,32),1750) entries && (sample.check ((4,17),1630) entries && (sample.check ((4,18),1750) entries && (sample.check ((4,19),1848) entries && (sample.check ((4,20),1948) entries && (sample.check ((4,21),2024) entries && (sample.check ((4,22),2099) entries && (sample.check ((4,23),2148) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N33
