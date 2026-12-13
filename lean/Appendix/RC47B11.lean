import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols11_0 : List Nat := columnHints% 47 9 39
private theorem check11_0 : sample.check ((9,39),6667) entries=true := by
  apply check_from_cache sample ((9,39),6667) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 47 9 40
private theorem check11_1 : sample.check ((9,40),6580) entries=true := by
  apply check_from_cache sample ((9,40),6580) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 47 9 41
private theorem check11_2 : sample.check ((9,41),6475) entries=true := by
  apply check_from_cache sample ((9,41),6475) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 47 9 42
private theorem check11_3 : sample.check ((9,42),6320) entries=true := by
  apply check_from_cache sample ((9,42),6320) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 47 9 43
private theorem check11_4 : sample.check ((9,43),6144) entries=true := by
  apply check_from_cache sample ((9,43),6144) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 47 9 44
private theorem check11_5 : sample.check ((9,44),5916) entries=true := by
  apply check_from_cache sample ((9,44),5916) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 47 9 45
private theorem check11_6 : sample.check ((9,45),5664) entries=true := by
  apply check_from_cache sample ((9,45),5664) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 47 10 28
private theorem check11_7 : sample.check ((10,28),5613) entries=true := by
  apply check_from_cache sample ((10,28),5613) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 47 10 29
private theorem check11_8 : sample.check ((10,29),5820) entries=true := by
  apply check_from_cache sample ((10,29),5820) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 47 10 30
private theorem check11_9 : sample.check ((10,30),6025) entries=true := by
  apply check_from_cache sample ((10,30),6025) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 47 10 31
private theorem check11_10 : sample.check ((10,31),6190) entries=true := by
  apply check_from_cache sample ((10,31),6190) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 47 10 32
private theorem check11_11 : sample.check ((10,32),6350) entries=true := by
  apply check_from_cache sample ((10,32),6350) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,39),6667) entries && (sample.check ((9,40),6580) entries && (sample.check ((9,41),6475) entries && (sample.check ((9,42),6320) entries && (sample.check ((9,43),6144) entries && (sample.check ((9,44),5916) entries && (sample.check ((9,45),5664) entries && (sample.check ((10,28),5613) entries && (sample.check ((10,29),5820) entries && (sample.check ((10,30),6025) entries && (sample.check ((10,31),6190) entries && (sample.check ((10,32),6350) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N47
