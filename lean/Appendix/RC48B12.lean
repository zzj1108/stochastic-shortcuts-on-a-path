import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols12_0 : List Nat := columnHints% 48 11 30
private theorem check12_0 : sample.check ((11,30),6216) entries=true := by
  apply check_from_cache sample ((11,30),6216) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 48 11 31
private theorem check12_1 : sample.check ((11,31),6429) entries=true := by
  apply check_from_cache sample ((11,31),6429) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_2 : List Nat := columnHints% 48 11 32
private theorem check12_2 : sample.check ((11,32),6600) entries=true := by
  apply check_from_cache sample ((11,32),6600) cols12_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_3 : List Nat := columnHints% 48 11 33
private theorem check12_3 : sample.check ((11,33),6765) entries=true := by
  apply check_from_cache sample ((11,33),6765) cols12_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_4 : List Nat := columnHints% 48 11 34
private theorem check12_4 : sample.check ((11,34),6886) entries=true := by
  apply check_from_cache sample ((11,34),6886) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 48 11 35
private theorem check12_5 : sample.check ((11,35),6998) entries=true := by
  apply check_from_cache sample ((11,35),6998) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 48 11 36
private theorem check12_6 : sample.check ((11,36),7064) entries=true := by
  apply check_from_cache sample ((11,36),7064) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 48 11 37
private theorem check12_7 : sample.check ((11,37),7118) entries=true := by
  apply check_from_cache sample ((11,37),7118) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 48 11 38
private theorem check12_8 : sample.check ((11,38),7124) entries=true := by
  apply check_from_cache sample ((11,38),7124) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 48 11 39
private theorem check12_9 : sample.check ((11,39),7115) entries=true := by
  apply check_from_cache sample ((11,39),7115) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 48 11 40
private theorem check12_10 : sample.check ((11,40),7056) entries=true := by
  apply check_from_cache sample ((11,40),7056) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 48 11 41
private theorem check12_11 : sample.check ((11,41),6979) entries=true := by
  apply check_from_cache sample ((11,41),6979) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,30),6216) entries && (sample.check ((11,31),6429) entries && (sample.check ((11,32),6600) entries && (sample.check ((11,33),6765) entries && (sample.check ((11,34),6886) entries && (sample.check ((11,35),6998) entries && (sample.check ((11,36),7064) entries && (sample.check ((11,37),7118) entries && (sample.check ((11,38),7124) entries && (sample.check ((11,39),7115) entries && (sample.check ((11,40),7056) entries && (sample.check ((11,41),6979) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N48
