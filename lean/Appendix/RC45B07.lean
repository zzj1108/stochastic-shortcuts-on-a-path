import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols7_0 : List Nat := columnHints% 45 8 42
private theorem check7_0 : sample.check ((8,42),5203) entries=true := by
  apply check_from_cache sample ((8,42),5203) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_1 : sample.check ((9,28),5172) entries=true := by decide +kernel
private def cols7_2 : List Nat := columnHints% 45 9 29
private theorem check7_2 : sample.check ((9,29),5350) entries=true := by
  apply check_from_cache sample ((9,29),5350) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 45 9 30
private theorem check7_3 : sample.check ((9,30),5490) entries=true := by
  apply check_from_cache sample ((9,30),5490) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 45 9 31
private theorem check7_4 : sample.check ((9,31),5625) entries=true := by
  apply check_from_cache sample ((9,31),5625) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 45 9 32
private theorem check7_5 : sample.check ((9,32),5720) entries=true := by
  apply check_from_cache sample ((9,32),5720) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 45 9 33
private theorem check7_6 : sample.check ((9,33),5807) entries=true := by
  apply check_from_cache sample ((9,33),5807) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 45 9 34
private theorem check7_7 : sample.check ((9,34),5852) entries=true := by
  apply check_from_cache sample ((9,34),5852) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 45 9 35
private theorem check7_8 : sample.check ((9,35),5886) entries=true := by
  apply check_from_cache sample ((9,35),5886) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 45 9 36
private theorem check7_9 : sample.check ((9,36),5876) entries=true := by
  apply check_from_cache sample ((9,36),5876) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 45 9 37
private theorem check7_10 : sample.check ((9,37),5852) entries=true := by
  apply check_from_cache sample ((9,37),5852) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 45 9 38
private theorem check7_11 : sample.check ((9,38),5782) entries=true := by
  apply check_from_cache sample ((9,38),5782) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,42),5203) entries && (sample.check ((9,28),5172) entries && (sample.check ((9,29),5350) entries && (sample.check ((9,30),5490) entries && (sample.check ((9,31),5625) entries && (sample.check ((9,32),5720) entries && (sample.check ((9,33),5807) entries && (sample.check ((9,34),5852) entries && (sample.check ((9,35),5886) entries && (sample.check ((9,36),5876) entries && (sample.check ((9,37),5852) entries && (sample.check ((9,38),5782) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N45
