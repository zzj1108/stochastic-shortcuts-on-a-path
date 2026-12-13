import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols8_0 : List Nat := columnHints% 45 9 39
private theorem check8_0 : sample.check ((9,39),5695) entries=true := by
  apply check_from_cache sample ((9,39),5695) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 45 9 40
private theorem check8_1 : sample.check ((9,40),5560) entries=true := by
  apply check_from_cache sample ((9,40),5560) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 45 9 41
private theorem check8_2 : sample.check ((9,41),5405) entries=true := by
  apply check_from_cache sample ((9,41),5405) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 45 9 42
private theorem check8_3 : sample.check ((9,42),5200) entries=true := by
  apply check_from_cache sample ((9,42),5200) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 45 10 29
private theorem check8_4 : sample.check ((10,29),5280) entries=true := by
  apply check_from_cache sample ((10,29),5280) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 45 10 30
private theorem check8_5 : sample.check ((10,30),5445) entries=true := by
  apply check_from_cache sample ((10,30),5445) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 45 10 31
private theorem check8_6 : sample.check ((10,31),5570) entries=true := by
  apply check_from_cache sample ((10,31),5570) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 45 10 32
private theorem check8_7 : sample.check ((10,32),5688) entries=true := by
  apply check_from_cache sample ((10,32),5688) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 45 10 33
private theorem check8_8 : sample.check ((10,33),5764) entries=true := by
  apply check_from_cache sample ((10,33),5764) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 45 10 34
private theorem check8_9 : sample.check ((10,34),5830) entries=true := by
  apply check_from_cache sample ((10,34),5830) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 45 10 35
private theorem check8_10 : sample.check ((10,35),5852) entries=true := by
  apply check_from_cache sample ((10,35),5852) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 45 10 36
private theorem check8_11 : sample.check ((10,36),5861) entries=true := by
  apply check_from_cache sample ((10,36),5861) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,39),5695) entries && (sample.check ((9,40),5560) entries && (sample.check ((9,41),5405) entries && (sample.check ((9,42),5200) entries && (sample.check ((10,29),5280) entries && (sample.check ((10,30),5445) entries && (sample.check ((10,31),5570) entries && (sample.check ((10,32),5688) entries && (sample.check ((10,33),5764) entries && (sample.check ((10,34),5830) entries && (sample.check ((10,35),5852) entries && (sample.check ((10,36),5861) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N45
