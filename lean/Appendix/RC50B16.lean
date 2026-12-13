import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols16_0 : List Nat := columnHints% 50 11 31
private theorem check16_0 : sample.check ((11,31),7047) entries=true := by
  apply check_from_cache sample ((11,31),7047) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 50 11 32
private theorem check16_1 : sample.check ((11,32),7260) entries=true := by
  apply check_from_cache sample ((11,32),7260) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 50 11 33
private theorem check16_2 : sample.check ((11,33),7469) entries=true := by
  apply check_from_cache sample ((11,33),7469) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 50 11 34
private theorem check16_3 : sample.check ((11,34),7634) entries=true := by
  apply check_from_cache sample ((11,34),7634) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 50 11 35
private theorem check16_4 : sample.check ((11,35),7792) entries=true := by
  apply check_from_cache sample ((11,35),7792) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 50 11 36
private theorem check16_5 : sample.check ((11,36),7904) entries=true := by
  apply check_from_cache sample ((11,36),7904) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 50 11 37
private theorem check16_6 : sample.check ((11,37),8006) entries=true := by
  apply check_from_cache sample ((11,37),8006) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 50 11 38
private theorem check16_7 : sample.check ((11,38),8060) entries=true := by
  apply check_from_cache sample ((11,38),8060) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 50 11 39
private theorem check16_8 : sample.check ((11,39),8101) entries=true := by
  apply check_from_cache sample ((11,39),8101) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 50 11 40
private theorem check16_9 : sample.check ((11,40),8092) entries=true := by
  apply check_from_cache sample ((11,40),8092) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 50 11 41
private theorem check16_10 : sample.check ((11,41),8067) entries=true := by
  apply check_from_cache sample ((11,41),8067) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 50 11 42
private theorem check16_11 : sample.check ((11,42),7990) entries=true := by
  apply check_from_cache sample ((11,42),7990) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,31),7047) entries && (sample.check ((11,32),7260) entries && (sample.check ((11,33),7469) entries && (sample.check ((11,34),7634) entries && (sample.check ((11,35),7792) entries && (sample.check ((11,36),7904) entries && (sample.check ((11,37),8006) entries && (sample.check ((11,38),8060) entries && (sample.check ((11,39),8101) entries && (sample.check ((11,40),8092) entries && (sample.check ((11,41),8067) entries && (sample.check ((11,42),7990) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N50
