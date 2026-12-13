import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols6_0 : List Nat := columnHints% 45 8 30
private theorem check6_0 : sample.check ((8,30),5520) entries=true := by
  apply check_from_cache sample ((8,30),5520) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 45 8 31
private theorem check6_1 : sample.check ((8,31),5632) entries=true := by
  apply check_from_cache sample ((8,31),5632) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 45 8 32
private theorem check6_2 : sample.check ((8,32),5738) entries=true := by
  apply check_from_cache sample ((8,32),5738) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 45 8 33
private theorem check6_3 : sample.check ((8,33),5804) entries=true := by
  apply check_from_cache sample ((8,33),5804) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 45 8 34
private theorem check6_4 : sample.check ((8,34),5861) entries=true := by
  apply check_from_cache sample ((8,34),5861) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 45 8 35
private theorem check6_5 : sample.check ((8,35),5876) entries=true := by
  apply check_from_cache sample ((8,35),5876) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 45 8 36
private theorem check6_6 : sample.check ((8,36),5879) entries=true := by
  apply check_from_cache sample ((8,36),5879) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 45 8 37
private theorem check6_7 : sample.check ((8,37),5838) entries=true := by
  apply check_from_cache sample ((8,37),5838) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 45 8 38
private theorem check6_8 : sample.check ((8,38),5782) entries=true := by
  apply check_from_cache sample ((8,38),5782) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 45 8 39
private theorem check6_9 : sample.check ((8,39),5680) entries=true := by
  apply check_from_cache sample ((8,39),5680) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 45 8 40
private theorem check6_10 : sample.check ((8,40),5560) entries=true := by
  apply check_from_cache sample ((8,40),5560) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 45 8 41
private theorem check6_11 : sample.check ((8,41),5392) entries=true := by
  apply check_from_cache sample ((8,41),5392) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,30),5520) entries && (sample.check ((8,31),5632) entries && (sample.check ((8,32),5738) entries && (sample.check ((8,33),5804) entries && (sample.check ((8,34),5861) entries && (sample.check ((8,35),5876) entries && (sample.check ((8,36),5879) entries && (sample.check ((8,37),5838) entries && (sample.check ((8,38),5782) entries && (sample.check ((8,39),5680) entries && (sample.check ((8,40),5560) entries && (sample.check ((8,41),5392) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N45
