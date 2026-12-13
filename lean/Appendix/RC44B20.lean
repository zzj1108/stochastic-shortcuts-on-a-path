import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols20_0 : List Nat := columnHints% 44 13 31
private theorem check20_0 : sample.check ((13,31),4962) entries=true := by
  apply check_from_cache sample ((13,31),4962) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 44 13 32
private theorem check20_1 : sample.check ((13,32),5064) entries=true := by
  apply check_from_cache sample ((13,32),5064) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 44 13 33
private theorem check20_2 : sample.check ((13,33),5155) entries=true := by
  apply check_from_cache sample ((13,33),5155) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 44 13 34
private theorem check20_3 : sample.check ((13,34),5200) entries=true := by
  apply check_from_cache sample ((13,34),5200) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_4 : List Nat := columnHints% 44 13 35
private theorem check20_4 : sample.check ((13,35),5231) entries=true := by
  apply check_from_cache sample ((13,35),5231) cols20_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_5 : List Nat := columnHints% 44 13 36
private theorem check20_5 : sample.check ((13,36),5214) entries=true := by
  apply check_from_cache sample ((13,36),5214) cols20_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_6 : List Nat := columnHints% 44 13 37
private theorem check20_6 : sample.check ((13,37),5180) entries=true := by
  apply check_from_cache sample ((13,37),5180) cols20_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_7 : List Nat := columnHints% 44 13 38
private theorem check20_7 : sample.check ((13,38),5096) entries=true := by
  apply check_from_cache sample ((13,38),5096) cols20_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_8 : List Nat := columnHints% 44 13 39
private theorem check20_8 : sample.check ((13,39),4992) entries=true := by
  apply check_from_cache sample ((13,39),4992) cols20_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_9 : List Nat := columnHints% 44 13 40
private theorem check20_9 : sample.check ((13,40),4836) entries=true := by
  apply check_from_cache sample ((13,40),4836) cols20_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_10 : List Nat := columnHints% 44 13 41
private theorem check20_10 : sample.check ((13,41),4657) entries=true := by
  apply check_from_cache sample ((13,41),4657) cols20_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_11 : sample.check ((13,42),4424) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,31),4962) entries && (sample.check ((13,32),5064) entries && (sample.check ((13,33),5155) entries && (sample.check ((13,34),5200) entries && (sample.check ((13,35),5231) entries && (sample.check ((13,36),5214) entries && (sample.check ((13,37),5180) entries && (sample.check ((13,38),5096) entries && (sample.check ((13,39),4992) entries && (sample.check ((13,40),4836) entries && (sample.check ((13,41),4657) entries && (sample.check ((13,42),4424) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N44
