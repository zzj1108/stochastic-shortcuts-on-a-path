import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols20_0 : List Nat := columnHints% 54 13 38
private theorem check20_0 : sample.check ((13,38),9776) entries=true := by
  apply check_from_cache sample ((13,38),9776) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 54 13 39
private theorem check20_1 : sample.check ((13,39),9932) entries=true := by
  apply check_from_cache sample ((13,39),9932) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 54 13 40
private theorem check20_2 : sample.check ((13,40),10036) entries=true := by
  apply check_from_cache sample ((13,40),10036) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 54 13 41
private theorem check20_3 : sample.check ((13,41),10127) entries=true := by
  apply check_from_cache sample ((13,41),10127) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_4 : List Nat := columnHints% 54 13 42
private theorem check20_4 : sample.check ((13,42),10164) entries=true := by
  apply check_from_cache sample ((13,42),10164) cols20_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_5 : List Nat := columnHints% 54 13 43
private theorem check20_5 : sample.check ((13,43),10185) entries=true := by
  apply check_from_cache sample ((13,43),10185) cols20_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_6 : List Nat := columnHints% 54 13 44
private theorem check20_6 : sample.check ((13,44),10150) entries=true := by
  apply check_from_cache sample ((13,44),10150) cols20_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_7 : List Nat := columnHints% 54 13 45
private theorem check20_7 : sample.check ((13,45),10096) entries=true := by
  apply check_from_cache sample ((13,45),10096) cols20_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_8 : List Nat := columnHints% 54 13 46
private theorem check20_8 : sample.check ((13,46),9984) entries=true := by
  apply check_from_cache sample ((13,46),9984) cols20_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_9 : List Nat := columnHints% 54 13 47
private theorem check20_9 : sample.check ((13,47),9850) entries=true := by
  apply check_from_cache sample ((13,47),9850) cols20_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_10 : List Nat := columnHints% 54 13 48
private theorem check20_10 : sample.check ((13,48),9656) entries=true := by
  apply check_from_cache sample ((13,48),9656) cols20_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_11 : List Nat := columnHints% 54 13 49
private theorem check20_11 : sample.check ((13,49),9437) entries=true := by
  apply check_from_cache sample ((13,49),9437) cols20_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,38),9776) entries && (sample.check ((13,39),9932) entries && (sample.check ((13,40),10036) entries && (sample.check ((13,41),10127) entries && (sample.check ((13,42),10164) entries && (sample.check ((13,43),10185) entries && (sample.check ((13,44),10150) entries && (sample.check ((13,45),10096) entries && (sample.check ((13,46),9984) entries && (sample.check ((13,47),9850) entries && (sample.check ((13,48),9656) entries && (sample.check ((13,49),9437) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N54
