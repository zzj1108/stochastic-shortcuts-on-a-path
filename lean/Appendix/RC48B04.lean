import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols4_0 : List Nat := columnHints% 48 5 37
private theorem check4_0 : sample.check ((5,37),6886) entries=true := by
  apply check_from_cache sample ((5,37),6886) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 48 5 38
private theorem check4_1 : sample.check ((5,38),6880) entries=true := by
  apply check_from_cache sample ((5,38),6880) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 48 5 39
private theorem check4_2 : sample.check ((5,39),6862) entries=true := by
  apply check_from_cache sample ((5,39),6862) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 48 5 40
private theorem check4_3 : sample.check ((5,40),6800) entries=true := by
  apply check_from_cache sample ((5,40),6800) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 48 5 41
private theorem check4_4 : sample.check ((5,41),6723) entries=true := by
  apply check_from_cache sample ((5,41),6723) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 48 5 42
private theorem check4_5 : sample.check ((5,42),6600) entries=true := by
  apply check_from_cache sample ((5,42),6600) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 48 5 43
private theorem check4_6 : sample.check ((5,43),6459) entries=true := by
  apply check_from_cache sample ((5,43),6459) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 48 5 44
private theorem check4_7 : sample.check ((5,44),6270) entries=true := by
  apply check_from_cache sample ((5,44),6270) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 48 5 45
private theorem check4_8 : sample.check ((5,45),6060) entries=true := by
  apply check_from_cache sample ((5,45),6060) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 48 6 29
private theorem check4_9 : sample.check ((6,29),6116) entries=true := by
  apply check_from_cache sample ((6,29),6116) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 48 6 30
private theorem check4_10 : sample.check ((6,30),6308) entries=true := by
  apply check_from_cache sample ((6,30),6308) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 48 6 31
private theorem check4_11 : sample.check ((6,31),6464) entries=true := by
  apply check_from_cache sample ((6,31),6464) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,37),6886) entries && (sample.check ((5,38),6880) entries && (sample.check ((5,39),6862) entries && (sample.check ((5,40),6800) entries && (sample.check ((5,41),6723) entries && (sample.check ((5,42),6600) entries && (sample.check ((5,43),6459) entries && (sample.check ((5,44),6270) entries && (sample.check ((5,45),6060) entries && (sample.check ((6,29),6116) entries && (sample.check ((6,30),6308) entries && (sample.check ((6,31),6464) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N48
