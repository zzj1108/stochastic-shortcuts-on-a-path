import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols8_0 : List Nat := columnHints% 33 6 29
private theorem check8_0 : sample.check ((6,29),2156) entries=true := by
  apply check_from_cache sample ((6,29),2156) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 33 6 30
private theorem check8_1 : sample.check ((6,30),2078) entries=true := by
  apply check_from_cache sample ((6,30),2078) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 33 6 31
private theorem check8_2 : sample.check ((6,31),1964) entries=true := by
  apply check_from_cache sample ((6,31),1964) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 33 6 32
private theorem check8_3 : sample.check ((6,32),1833) entries=true := by
  apply check_from_cache sample ((6,32),1833) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 33 7 18
private theorem check8_4 : sample.check ((7,18),1680) entries=true := by
  apply check_from_cache sample ((7,18),1680) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 33 7 19
private theorem check8_5 : sample.check ((7,19),1812) entries=true := by
  apply check_from_cache sample ((7,19),1812) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 33 7 20
private theorem check8_6 : sample.check ((7,20),1918) entries=true := by
  apply check_from_cache sample ((7,20),1918) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 33 7 21
private theorem check8_7 : sample.check ((7,21),2023) entries=true := by
  apply check_from_cache sample ((7,21),2023) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 33 7 22
private theorem check8_8 : sample.check ((7,22),2100) entries=true := by
  apply check_from_cache sample ((7,22),2100) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 33 7 23
private theorem check8_9 : sample.check ((7,23),2173) entries=true := by
  apply check_from_cache sample ((7,23),2173) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 33 7 24
private theorem check8_10 : sample.check ((7,24),2216) entries=true := by
  apply check_from_cache sample ((7,24),2216) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 33 7 25
private theorem check8_11 : sample.check ((7,25),2252) entries=true := by
  apply check_from_cache sample ((7,25),2252) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,29),2156) entries && (sample.check ((6,30),2078) entries && (sample.check ((6,31),1964) entries && (sample.check ((6,32),1833) entries && (sample.check ((7,18),1680) entries && (sample.check ((7,19),1812) entries && (sample.check ((7,20),1918) entries && (sample.check ((7,21),2023) entries && (sample.check ((7,22),2100) entries && (sample.check ((7,23),2173) entries && (sample.check ((7,24),2216) entries && (sample.check ((7,25),2252) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N33
