import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols18_0 : List Nat := columnHints% 47 14 41
private theorem check18_0 : sample.check ((14,41),6188) entries=true := by
  apply check_from_cache sample ((14,41),6188) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 47 14 42
private theorem check18_1 : sample.check ((14,42),6055) entries=true := by
  apply check_from_cache sample ((14,42),6055) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check18_2 : sample.check ((14,43),5866) entries=true := by decide +kernel
private theorem check18_3 : sample.check ((14,44),5652) entries=true := by decide +kernel
private theorem check18_4 : sample.check ((15,32),5688) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((15,33),5868) entries=true := by decide +kernel
private def cols18_6 : List Nat := columnHints% 47 15 34
private theorem check18_6 : sample.check ((15,34),6000) entries=true := by
  apply check_from_cache sample ((15,34),6000) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 47 15 35
private theorem check18_7 : sample.check ((15,35),6120) entries=true := by
  apply check_from_cache sample ((15,35),6120) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 47 15 36
private theorem check18_8 : sample.check ((15,36),6190) entries=true := by
  apply check_from_cache sample ((15,36),6190) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 47 15 37
private theorem check18_9 : sample.check ((15,37),6245) entries=true := by
  apply check_from_cache sample ((15,37),6245) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 47 15 38
private theorem check18_10 : sample.check ((15,38),6248) entries=true := by
  apply check_from_cache sample ((15,38),6248) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 47 15 39
private theorem check18_11 : sample.check ((15,39),6233) entries=true := by
  apply check_from_cache sample ((15,39),6233) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,41),6188) entries && (sample.check ((14,42),6055) entries && (sample.check ((14,43),5866) entries && (sample.check ((14,44),5652) entries && (sample.check ((15,32),5688) entries && (sample.check ((15,33),5868) entries && (sample.check ((15,34),6000) entries && (sample.check ((15,35),6120) entries && (sample.check ((15,36),6190) entries && (sample.check ((15,37),6245) entries && (sample.check ((15,38),6248) entries && (sample.check ((15,39),6233) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N47
