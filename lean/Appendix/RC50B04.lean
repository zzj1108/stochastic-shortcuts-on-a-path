import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols4_0 : List Nat := columnHints% 50 4 31
private theorem check4_0 : sample.check ((4,31),6786) entries=true := by
  apply check_from_cache sample ((4,31),6786) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 50 4 32
private theorem check4_1 : sample.check ((4,32),6967) entries=true := by
  apply check_from_cache sample ((4,32),6967) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 50 4 33
private theorem check4_2 : sample.check ((4,33),7112) entries=true := by
  apply check_from_cache sample ((4,33),7112) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 50 4 34
private theorem check4_3 : sample.check ((4,34),7255) entries=true := by
  apply check_from_cache sample ((4,34),7255) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 50 4 35
private theorem check4_4 : sample.check ((4,35),7360) entries=true := by
  apply check_from_cache sample ((4,35),7360) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 50 4 36
private theorem check4_5 : sample.check ((4,36),7460) entries=true := by
  apply check_from_cache sample ((4,36),7460) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 50 4 37
private theorem check4_6 : sample.check ((4,37),7520) entries=true := by
  apply check_from_cache sample ((4,37),7520) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 50 4 38
private theorem check4_7 : sample.check ((4,38),7572) entries=true := by
  apply check_from_cache sample ((4,38),7572) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 50 4 39
private theorem check4_8 : sample.check ((4,39),7582) entries=true := by
  apply check_from_cache sample ((4,39),7582) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 50 4 40
private theorem check4_9 : sample.check ((4,40),7581) entries=true := by
  apply check_from_cache sample ((4,40),7581) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 50 4 41
private theorem check4_10 : sample.check ((4,41),7536) entries=true := by
  apply check_from_cache sample ((4,41),7536) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 50 4 42
private theorem check4_11 : sample.check ((4,42),7477) entries=true := by
  apply check_from_cache sample ((4,42),7477) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,31),6786) entries && (sample.check ((4,32),6967) entries && (sample.check ((4,33),7112) entries && (sample.check ((4,34),7255) entries && (sample.check ((4,35),7360) entries && (sample.check ((4,36),7460) entries && (sample.check ((4,37),7520) entries && (sample.check ((4,38),7572) entries && (sample.check ((4,39),7582) entries && (sample.check ((4,40),7581) entries && (sample.check ((4,41),7536) entries && (sample.check ((4,42),7477) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N50
