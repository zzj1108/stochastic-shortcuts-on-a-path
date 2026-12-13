import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols4_0 : List Nat := columnHints% 25 3 21
private theorem check4_0 : sample.check ((3,21),924) entries=true := by
  apply check_from_cache sample ((3,21),924) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 25 3 22
private theorem check4_1 : sample.check ((3,22),888) entries=true := by
  apply check_from_cache sample ((3,22),888) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 25 3 23
private theorem check4_2 : sample.check ((3,23),842) entries=true := by
  apply check_from_cache sample ((3,23),842) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 25 3 24
private theorem check4_3 : sample.check ((3,24),770) entries=true := by
  apply check_from_cache sample ((3,24),770) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 25 4 12
private theorem check4_4 : sample.check ((4,12),622) entries=true := by
  apply check_from_cache sample ((4,12),622) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 25 4 13
private theorem check4_5 : sample.check ((4,13),692) entries=true := by
  apply check_from_cache sample ((4,13),692) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 25 4 14
private theorem check4_6 : sample.check ((4,14),765) entries=true := by
  apply check_from_cache sample ((4,14),765) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 25 4 15
private theorem check4_7 : sample.check ((4,15),820) entries=true := by
  apply check_from_cache sample ((4,15),820) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 25 4 16
private theorem check4_8 : sample.check ((4,16),875) entries=true := by
  apply check_from_cache sample ((4,16),875) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 25 4 17
private theorem check4_9 : sample.check ((4,17),910) entries=true := by
  apply check_from_cache sample ((4,17),910) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 25 4 18
private theorem check4_10 : sample.check ((4,18),942) entries=true := by
  apply check_from_cache sample ((4,18),942) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 25 4 19
private theorem check4_11 : sample.check ((4,19),952) entries=true := by
  apply check_from_cache sample ((4,19),952) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,21),924) entries && (sample.check ((3,22),888) entries && (sample.check ((3,23),842) entries && (sample.check ((3,24),770) entries && (sample.check ((4,12),622) entries && (sample.check ((4,13),692) entries && (sample.check ((4,14),765) entries && (sample.check ((4,15),820) entries && (sample.check ((4,16),875) entries && (sample.check ((4,17),910) entries && (sample.check ((4,18),942) entries && (sample.check ((4,19),952) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N25
