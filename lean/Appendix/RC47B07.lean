import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols7_0 : List Nat := columnHints% 47 7 27
private theorem check7_0 : sample.check ((7,27),5512) entries=true := by
  apply check_from_cache sample ((7,27),5512) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 47 7 28
private theorem check7_1 : sample.check ((7,28),5710) entries=true := by
  apply check_from_cache sample ((7,28),5710) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 47 7 29
private theorem check7_2 : sample.check ((7,29),5909) entries=true := by
  apply check_from_cache sample ((7,29),5909) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 47 7 30
private theorem check7_3 : sample.check ((7,30),6072) entries=true := by
  apply check_from_cache sample ((7,30),6072) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 47 7 31
private theorem check7_4 : sample.check ((7,31),6233) entries=true := by
  apply check_from_cache sample ((7,31),6233) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 47 7 32
private theorem check7_5 : sample.check ((7,32),6356) entries=true := by
  apply check_from_cache sample ((7,32),6356) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 47 7 33
private theorem check7_6 : sample.check ((7,33),6474) entries=true := by
  apply check_from_cache sample ((7,33),6474) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 47 7 34
private theorem check7_7 : sample.check ((7,34),6552) entries=true := by
  apply check_from_cache sample ((7,34),6552) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 47 7 35
private theorem check7_8 : sample.check ((7,35),6622) entries=true := by
  apply check_from_cache sample ((7,35),6622) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 47 7 36
private theorem check7_9 : sample.check ((7,36),6650) entries=true := by
  apply check_from_cache sample ((7,36),6650) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 47 7 37
private theorem check7_10 : sample.check ((7,37),6667) entries=true := by
  apply check_from_cache sample ((7,37),6667) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 47 7 38
private theorem check7_11 : sample.check ((7,38),6640) entries=true := by
  apply check_from_cache sample ((7,38),6640) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,27),5512) entries && (sample.check ((7,28),5710) entries && (sample.check ((7,29),5909) entries && (sample.check ((7,30),6072) entries && (sample.check ((7,31),6233) entries && (sample.check ((7,32),6356) entries && (sample.check ((7,33),6474) entries && (sample.check ((7,34),6552) entries && (sample.check ((7,35),6622) entries && (sample.check ((7,36),6650) entries && (sample.check ((7,37),6667) entries && (sample.check ((7,38),6640) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N47
