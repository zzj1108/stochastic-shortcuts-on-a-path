import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private theorem check17_0 : sample.check ((14,45),6040) entries=true := by decide +kernel
private theorem check17_1 : sample.check ((15,33),6204) entries=true := by decide +kernel
private theorem check17_2 : sample.check ((15,34),6360) entries=true := by decide +kernel
private def cols17_3 : List Nat := columnHints% 48 15 35
private theorem check17_3 : sample.check ((15,35),6505) entries=true := by
  apply check_from_cache sample ((15,35),6505) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 48 15 36
private theorem check17_4 : sample.check ((15,36),6600) entries=true := by
  apply check_from_cache sample ((15,36),6600) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 48 15 37
private theorem check17_5 : sample.check ((15,37),6681) entries=true := by
  apply check_from_cache sample ((15,37),6681) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 48 15 38
private theorem check17_6 : sample.check ((15,38),6710) entries=true := by
  apply check_from_cache sample ((15,38),6710) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 48 15 39
private theorem check17_7 : sample.check ((15,39),6722) entries=true := by
  apply check_from_cache sample ((15,39),6722) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 48 15 40
private theorem check17_8 : sample.check ((15,40),6680) entries=true := by
  apply check_from_cache sample ((15,40),6680) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_9 : sample.check ((15,41),6618) entries=true := by decide +kernel
private theorem check17_10 : sample.check ((15,42),6500) entries=true := by decide +kernel
private theorem check17_11 : sample.check ((15,43),6359) entries=true := by decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,45),6040) entries && (sample.check ((15,33),6204) entries && (sample.check ((15,34),6360) entries && (sample.check ((15,35),6505) entries && (sample.check ((15,36),6600) entries && (sample.check ((15,37),6681) entries && (sample.check ((15,38),6710) entries && (sample.check ((15,39),6722) entries && (sample.check ((15,40),6680) entries && (sample.check ((15,41),6618) entries && (sample.check ((15,42),6500) entries && (sample.check ((15,43),6359) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N48
