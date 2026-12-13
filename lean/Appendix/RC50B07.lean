import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols7_0 : List Nat := columnHints% 50 5 48
private theorem check7_0 : sample.check ((5,48),6524) entries=true := by
  apply check_from_cache sample ((5,48),6524) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 50 6 29
private theorem check7_1 : sample.check ((6,29),6644) entries=true := by
  apply check_from_cache sample ((6,29),6644) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 50 6 30
private theorem check7_2 : sample.check ((6,30),6872) entries=true := by
  apply check_from_cache sample ((6,30),6872) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 50 6 31
private theorem check7_3 : sample.check ((6,31),7064) entries=true := by
  apply check_from_cache sample ((6,31),7064) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 50 6 32
private theorem check7_4 : sample.check ((6,32),7256) entries=true := by
  apply check_from_cache sample ((6,32),7256) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 50 6 33
private theorem check7_5 : sample.check ((6,33),7410) entries=true := by
  apply check_from_cache sample ((6,33),7410) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 50 6 34
private theorem check7_6 : sample.check ((6,34),7561) entries=true := by
  apply check_from_cache sample ((6,34),7561) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 50 6 35
private theorem check7_7 : sample.check ((6,35),7672) entries=true := by
  apply check_from_cache sample ((6,35),7672) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 50 6 36
private theorem check7_8 : sample.check ((6,36),7777) entries=true := by
  apply check_from_cache sample ((6,36),7777) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 50 6 37
private theorem check7_9 : sample.check ((6,37),7840) entries=true := by
  apply check_from_cache sample ((6,37),7840) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 50 6 38
private theorem check7_10 : sample.check ((6,38),7894) entries=true := by
  apply check_from_cache sample ((6,38),7894) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 50 6 39
private theorem check7_11 : sample.check ((6,39),7904) entries=true := by
  apply check_from_cache sample ((6,39),7904) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,48),6524) entries && (sample.check ((6,29),6644) entries && (sample.check ((6,30),6872) entries && (sample.check ((6,31),7064) entries && (sample.check ((6,32),7256) entries && (sample.check ((6,33),7410) entries && (sample.check ((6,34),7561) entries && (sample.check ((6,35),7672) entries && (sample.check ((6,36),7777) entries && (sample.check ((6,37),7840) entries && (sample.check ((6,38),7894) entries && (sample.check ((6,39),7904) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N50
