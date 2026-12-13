import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols8_0 : List Nat := columnHints% 49 7 45
private theorem check8_0 : sample.check ((7,45),6857) entries=true := by
  apply check_from_cache sample ((7,45),6857) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 49 7 46
private theorem check8_1 : sample.check ((7,46),6612) entries=true := by
  apply check_from_cache sample ((7,46),6612) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 49 7 47
private theorem check8_2 : sample.check ((7,47),6343) entries=true := by
  apply check_from_cache sample ((7,47),6343) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 49 8 29
private theorem check8_3 : sample.check ((8,29),6450) entries=true := by
  apply check_from_cache sample ((8,29),6450) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 49 8 30
private theorem check8_4 : sample.check ((8,30),6676) entries=true := by
  apply check_from_cache sample ((8,30),6676) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 49 8 31
private theorem check8_5 : sample.check ((8,31),6864) entries=true := by
  apply check_from_cache sample ((8,31),6864) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 49 8 32
private theorem check8_6 : sample.check ((8,32),7050) entries=true := by
  apply check_from_cache sample ((8,32),7050) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 49 8 33
private theorem check8_7 : sample.check ((8,33),7196) entries=true := by
  apply check_from_cache sample ((8,33),7196) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 49 8 34
private theorem check8_8 : sample.check ((8,34),7337) entries=true := by
  apply check_from_cache sample ((8,34),7337) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 49 8 35
private theorem check8_9 : sample.check ((8,35),7436) entries=true := by
  apply check_from_cache sample ((8,35),7436) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 49 8 36
private theorem check8_10 : sample.check ((8,36),7527) entries=true := by
  apply check_from_cache sample ((8,36),7527) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 49 8 37
private theorem check8_11 : sample.check ((8,37),7574) entries=true := by
  apply check_from_cache sample ((8,37),7574) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,45),6857) entries && (sample.check ((7,46),6612) entries && (sample.check ((7,47),6343) entries && (sample.check ((8,29),6450) entries && (sample.check ((8,30),6676) entries && (sample.check ((8,31),6864) entries && (sample.check ((8,32),7050) entries && (sample.check ((8,33),7196) entries && (sample.check ((8,34),7337) entries && (sample.check ((8,35),7436) entries && (sample.check ((8,36),7527) entries && (sample.check ((8,37),7574) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N49
