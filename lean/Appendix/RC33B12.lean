import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols12_0 : List Nat := columnHints% 33 10 21
private theorem check12_0 : sample.check ((10,21),1800) entries=true := by
  apply check_from_cache sample ((10,21),1800) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 33 10 22
private theorem check12_1 : sample.check ((10,22),1911) entries=true := by
  apply check_from_cache sample ((10,22),1911) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 33 10 23
private theorem check12_2 : sample.check ((10,23),1990) entries=true := by
  apply check_from_cache sample ((10,23),1990) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 33 10 24
private theorem check12_3 : sample.check ((10,24),2062) entries=true := by
  apply check_from_cache sample ((10,24),2062) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 33 10 25
private theorem check12_4 : sample.check ((10,25),2100) entries=true := by
  apply check_from_cache sample ((10,25),2100) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 33 10 26
private theorem check12_5 : sample.check ((10,26),2128) entries=true := by
  apply check_from_cache sample ((10,26),2128) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 33 10 27
private theorem check12_6 : sample.check ((10,27),2120) entries=true := by
  apply check_from_cache sample ((10,27),2120) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 33 10 28
private theorem check12_7 : sample.check ((10,28),2099) entries=true := by
  apply check_from_cache sample ((10,28),2099) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 33 10 29
private theorem check12_8 : sample.check ((10,29),2040) entries=true := by
  apply check_from_cache sample ((10,29),2040) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 33 10 30
private theorem check12_9 : sample.check ((10,30),1965) entries=true := by
  apply check_from_cache sample ((10,30),1965) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 33 10 31
private theorem check12_10 : sample.check ((10,31),1850) entries=true := by
  apply check_from_cache sample ((10,31),1850) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_11 : sample.check ((10,32),1716) entries=true := by decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,21),1800) entries && (sample.check ((10,22),1911) entries && (sample.check ((10,23),1990) entries && (sample.check ((10,24),2062) entries && (sample.check ((10,25),2100) entries && (sample.check ((10,26),2128) entries && (sample.check ((10,27),2120) entries && (sample.check ((10,28),2099) entries && (sample.check ((10,29),2040) entries && (sample.check ((10,30),1965) entries && (sample.check ((10,31),1850) entries && (sample.check ((10,32),1716) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N33
