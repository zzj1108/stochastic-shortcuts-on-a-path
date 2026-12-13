import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols13_0 : List Nat := columnHints% 47 10 45
private theorem check13_0 : sample.check ((10,45),5644) entries=true := by
  apply check_from_cache sample ((10,45),5644) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 47 11 29
private theorem check13_1 : sample.check ((11,29),5732) entries=true := by
  apply check_from_cache sample ((11,29),5732) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 47 11 30
private theorem check13_2 : sample.check ((11,30),5928) entries=true := by
  apply check_from_cache sample ((11,30),5928) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 47 11 31
private theorem check13_3 : sample.check ((11,31),6120) entries=true := by
  apply check_from_cache sample ((11,31),6120) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 47 11 32
private theorem check13_4 : sample.check ((11,32),6270) entries=true := by
  apply check_from_cache sample ((11,32),6270) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 47 11 33
private theorem check13_5 : sample.check ((11,33),6413) entries=true := by
  apply check_from_cache sample ((11,33),6413) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 47 11 34
private theorem check13_6 : sample.check ((11,34),6512) entries=true := by
  apply check_from_cache sample ((11,34),6512) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 47 11 35
private theorem check13_7 : sample.check ((11,35),6601) entries=true := by
  apply check_from_cache sample ((11,35),6601) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 47 11 36
private theorem check13_8 : sample.check ((11,36),6644) entries=true := by
  apply check_from_cache sample ((11,36),6644) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 47 11 37
private theorem check13_9 : sample.check ((11,37),6674) entries=true := by
  apply check_from_cache sample ((11,37),6674) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 47 11 38
private theorem check13_10 : sample.check ((11,38),6656) entries=true := by
  apply check_from_cache sample ((11,38),6656) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 47 11 39
private theorem check13_11 : sample.check ((11,39),6622) entries=true := by
  apply check_from_cache sample ((11,39),6622) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,45),5644) entries && (sample.check ((11,29),5732) entries && (sample.check ((11,30),5928) entries && (sample.check ((11,31),6120) entries && (sample.check ((11,32),6270) entries && (sample.check ((11,33),6413) entries && (sample.check ((11,34),6512) entries && (sample.check ((11,35),6601) entries && (sample.check ((11,36),6644) entries && (sample.check ((11,37),6674) entries && (sample.check ((11,38),6656) entries && (sample.check ((11,39),6622) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N47
