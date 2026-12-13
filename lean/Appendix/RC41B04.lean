import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols4_0 : List Nat := columnHints% 41 4 29
private theorem check4_0 : sample.check ((4,29),4124) entries=true := by
  apply check_from_cache sample ((4,29),4124) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 41 4 30
private theorem check4_1 : sample.check ((4,30),4185) entries=true := by
  apply check_from_cache sample ((4,30),4185) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 41 4 31
private theorem check4_2 : sample.check ((4,31),4212) entries=true := by
  apply check_from_cache sample ((4,31),4212) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 41 4 32
private theorem check4_3 : sample.check ((4,32),4231) entries=true := by
  apply check_from_cache sample ((4,32),4231) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 41 4 33
private theorem check4_4 : sample.check ((4,33),4214) entries=true := by
  apply check_from_cache sample ((4,33),4214) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 41 4 34
private theorem check4_5 : sample.check ((4,34),4186) entries=true := by
  apply check_from_cache sample ((4,34),4186) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 41 4 35
private theorem check4_6 : sample.check ((4,35),4120) entries=true := by
  apply check_from_cache sample ((4,35),4120) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 41 4 36
private theorem check4_7 : sample.check ((4,36),4040) entries=true := by
  apply check_from_cache sample ((4,36),4040) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 41 4 37
private theorem check4_8 : sample.check ((4,37),3920) entries=true := by
  apply check_from_cache sample ((4,37),3920) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 41 4 38
private theorem check4_9 : sample.check ((4,38),3783) entries=true := by
  apply check_from_cache sample ((4,38),3783) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 41 4 39
private theorem check4_10 : sample.check ((4,39),3604) entries=true := by
  apply check_from_cache sample ((4,39),3604) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 41 5 23
private theorem check4_11 : sample.check ((5,23),3512) entries=true := by
  apply check_from_cache sample ((5,23),3512) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,29),4124) entries && (sample.check ((4,30),4185) entries && (sample.check ((4,31),4212) entries && (sample.check ((4,32),4231) entries && (sample.check ((4,33),4214) entries && (sample.check ((4,34),4186) entries && (sample.check ((4,35),4120) entries && (sample.check ((4,36),4040) entries && (sample.check ((4,37),3920) entries && (sample.check ((4,38),3783) entries && (sample.check ((4,39),3604) entries && (sample.check ((5,23),3512) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N41
