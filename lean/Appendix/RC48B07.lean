import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols7_0 : List Nat := columnHints% 48 7 39
private theorem check7_0 : sample.check ((7,39),7072) entries=true := by
  apply check_from_cache sample ((7,39),7072) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 48 7 40
private theorem check7_1 : sample.check ((7,40),7008) entries=true := by
  apply check_from_cache sample ((7,40),7008) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 48 7 41
private theorem check7_2 : sample.check ((7,41),6928) entries=true := by
  apply check_from_cache sample ((7,41),6928) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 48 7 42
private theorem check7_3 : sample.check ((7,42),6800) entries=true := by
  apply check_from_cache sample ((7,42),6800) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 48 7 43
private theorem check7_4 : sample.check ((7,43),6653) entries=true := by
  apply check_from_cache sample ((7,43),6653) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 48 7 44
private theorem check7_5 : sample.check ((7,44),6456) entries=true := by
  apply check_from_cache sample ((7,44),6456) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 48 7 45
private theorem check7_6 : sample.check ((7,45),6237) entries=true := by
  apply check_from_cache sample ((7,45),6237) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 48 8 29
private theorem check7_7 : sample.check ((8,29),6180) entries=true := by
  apply check_from_cache sample ((8,29),6180) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 48 8 30
private theorem check7_8 : sample.check ((8,30),6387) entries=true := by
  apply check_from_cache sample ((8,30),6387) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 48 8 31
private theorem check7_9 : sample.check ((8,31),6556) entries=true := by
  apply check_from_cache sample ((8,31),6556) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 48 8 32
private theorem check7_10 : sample.check ((8,32),6722) entries=true := by
  apply check_from_cache sample ((8,32),6722) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 48 8 33
private theorem check7_11 : sample.check ((8,33),6848) entries=true := by
  apply check_from_cache sample ((8,33),6848) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,39),7072) entries && (sample.check ((7,40),7008) entries && (sample.check ((7,41),6928) entries && (sample.check ((7,42),6800) entries && (sample.check ((7,43),6653) entries && (sample.check ((7,44),6456) entries && (sample.check ((7,45),6237) entries && (sample.check ((8,29),6180) entries && (sample.check ((8,30),6387) entries && (sample.check ((8,31),6556) entries && (sample.check ((8,32),6722) entries && (sample.check ((8,33),6848) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N48
