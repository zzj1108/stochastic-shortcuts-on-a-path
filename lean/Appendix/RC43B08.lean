import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols8_0 : List Nat := columnHints% 43 7 29
private theorem check8_0 : sample.check ((7,29),4837) entries=true := by
  apply check_from_cache sample ((7,29),4837) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 43 7 30
private theorem check8_1 : sample.check ((7,30),4928) entries=true := by
  apply check_from_cache sample ((7,30),4928) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 43 7 31
private theorem check8_2 : sample.check ((7,31),5013) entries=true := by
  apply check_from_cache sample ((7,31),5013) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 43 7 32
private theorem check8_3 : sample.check ((7,32),5060) entries=true := by
  apply check_from_cache sample ((7,32),5060) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 43 7 33
private theorem check8_4 : sample.check ((7,33),5098) entries=true := by
  apply check_from_cache sample ((7,33),5098) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 43 7 34
private theorem check8_5 : sample.check ((7,34),5096) entries=true := by
  apply check_from_cache sample ((7,34),5096) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 43 7 35
private theorem check8_6 : sample.check ((7,35),5082) entries=true := by
  apply check_from_cache sample ((7,35),5082) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 43 7 36
private theorem check8_7 : sample.check ((7,36),5026) entries=true := by
  apply check_from_cache sample ((7,36),5026) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 43 7 37
private theorem check8_8 : sample.check ((7,37),4955) entries=true := by
  apply check_from_cache sample ((7,37),4955) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 43 7 38
private theorem check8_9 : sample.check ((7,38),4840) entries=true := by
  apply check_from_cache sample ((7,38),4840) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 43 7 39
private theorem check8_10 : sample.check ((7,39),4707) entries=true := by
  apply check_from_cache sample ((7,39),4707) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 43 7 40
private theorem check8_11 : sample.check ((7,40),4528) entries=true := by
  apply check_from_cache sample ((7,40),4528) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,29),4837) entries && (sample.check ((7,30),4928) entries && (sample.check ((7,31),5013) entries && (sample.check ((7,32),5060) entries && (sample.check ((7,33),5098) entries && (sample.check ((7,34),5096) entries && (sample.check ((7,35),5082) entries && (sample.check ((7,36),5026) entries && (sample.check ((7,37),4955) entries && (sample.check ((7,38),4840) entries && (sample.check ((7,39),4707) entries && (sample.check ((7,40),4528) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N43
