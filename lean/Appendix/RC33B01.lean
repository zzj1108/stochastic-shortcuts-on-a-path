import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols1_0 : List Nat := columnHints% 33 1 21
private theorem check1_0 : sample.check ((1,21),1794) entries=true := by
  apply check_from_cache sample ((1,21),1794) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 33 1 22
private theorem check1_1 : sample.check ((1,22),1850) entries=true := by
  apply check_from_cache sample ((1,22),1850) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 33 1 23
private theorem check1_2 : sample.check ((1,23),1905) entries=true := by
  apply check_from_cache sample ((1,23),1905) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 33 1 24
private theorem check1_3 : sample.check ((1,24),1936) entries=true := by
  apply check_from_cache sample ((1,24),1936) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 33 1 25
private theorem check1_4 : sample.check ((1,25),1963) entries=true := by
  apply check_from_cache sample ((1,25),1963) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 33 1 26
private theorem check1_5 : sample.check ((1,26),1964) entries=true := by
  apply check_from_cache sample ((1,26),1964) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 33 1 27
private theorem check1_6 : sample.check ((1,27),1958) entries=true := by
  apply check_from_cache sample ((1,27),1958) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 33 1 28
private theorem check1_7 : sample.check ((1,28),1924) entries=true := by
  apply check_from_cache sample ((1,28),1924) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 33 1 29
private theorem check1_8 : sample.check ((1,29),1880) entries=true := by
  apply check_from_cache sample ((1,29),1880) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 33 1 30
private theorem check1_9 : sample.check ((1,30),1806) entries=true := by
  apply check_from_cache sample ((1,30),1806) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 33 1 31
private theorem check1_10 : sample.check ((1,31),1719) entries=true := by
  apply check_from_cache sample ((1,31),1719) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 33 2 18
private theorem check1_11 : sample.check ((2,18),1648) entries=true := by
  apply check_from_cache sample ((2,18),1648) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,21),1794) entries && (sample.check ((1,22),1850) entries && (sample.check ((1,23),1905) entries && (sample.check ((1,24),1936) entries && (sample.check ((1,25),1963) entries && (sample.check ((1,26),1964) entries && (sample.check ((1,27),1958) entries && (sample.check ((1,28),1924) entries && (sample.check ((1,29),1880) entries && (sample.check ((1,30),1806) entries && (sample.check ((1,31),1719) entries && (sample.check ((2,18),1648) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N33
