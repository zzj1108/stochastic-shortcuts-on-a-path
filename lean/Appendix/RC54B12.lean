import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols12_0 : List Nat := columnHints% 54 8 50
private theorem check12_0 : sample.check ((8,50),9146) entries=true := by
  apply check_from_cache sample ((8,50),9146) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 54 8 51
private theorem check12_1 : sample.check ((8,51),8834) entries=true := by
  apply check_from_cache sample ((8,51),8834) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 54 8 52
private theorem check12_2 : sample.check ((8,52),8495) entries=true := by
  apply check_from_cache sample ((8,52),8495) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 54 9 31
private theorem check12_3 : sample.check ((9,31),8415) entries=true := by
  apply check_from_cache sample ((9,31),8415) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 54 9 32
private theorem check12_4 : sample.check ((9,32),8690) entries=true := by
  apply check_from_cache sample ((9,32),8690) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 54 9 33
private theorem check12_5 : sample.check ((9,33),8966) entries=true := by
  apply check_from_cache sample ((9,33),8966) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 54 9 34
private theorem check12_6 : sample.check ((9,34),9200) entries=true := by
  apply check_from_cache sample ((9,34),9200) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 54 9 35
private theorem check12_7 : sample.check ((9,35),9432) entries=true := by
  apply check_from_cache sample ((9,35),9432) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 54 9 36
private theorem check12_8 : sample.check ((9,36),9620) entries=true := by
  apply check_from_cache sample ((9,36),9620) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 54 9 37
private theorem check12_9 : sample.check ((9,37),9803) entries=true := by
  apply check_from_cache sample ((9,37),9803) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 54 9 38
private theorem check12_10 : sample.check ((9,38),9940) entries=true := by
  apply check_from_cache sample ((9,38),9940) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 54 9 39
private theorem check12_11 : sample.check ((9,39),10069) entries=true := by
  apply check_from_cache sample ((9,39),10069) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,50),9146) entries && (sample.check ((8,51),8834) entries && (sample.check ((8,52),8495) entries && (sample.check ((9,31),8415) entries && (sample.check ((9,32),8690) entries && (sample.check ((9,33),8966) entries && (sample.check ((9,34),9200) entries && (sample.check ((9,35),9432) entries && (sample.check ((9,36),9620) entries && (sample.check ((9,37),9803) entries && (sample.check ((9,38),9940) entries && (sample.check ((9,39),10069) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N54
