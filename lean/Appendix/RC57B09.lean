import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols9_0 : List Nat := columnHints% 57 9 41
private theorem check9_0 : sample.check ((9,41),11825) entries=true := by
  apply check_from_cache sample ((9,41),11825) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 57 9 42
private theorem check9_1 : sample.check ((9,42),11920) entries=true := by
  apply check_from_cache sample ((9,42),11920) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 57 9 43
private theorem check9_2 : sample.check ((9,43),12004) entries=true := by
  apply check_from_cache sample ((9,43),12004) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 57 9 44
private theorem check9_3 : sample.check ((9,44),12036) entries=true := by
  apply check_from_cache sample ((9,44),12036) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 57 9 45
private theorem check9_4 : sample.check ((9,45),12054) entries=true := by
  apply check_from_cache sample ((9,45),12054) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 57 9 46
private theorem check9_5 : sample.check ((9,46),12018) entries=true := by
  apply check_from_cache sample ((9,46),12018) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 57 9 47
private theorem check9_6 : sample.check ((9,47),11965) entries=true := by
  apply check_from_cache sample ((9,47),11965) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 57 9 48
private theorem check9_7 : sample.check ((9,48),11856) entries=true := by
  apply check_from_cache sample ((9,48),11856) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 57 9 49
private theorem check9_8 : sample.check ((9,49),11727) entries=true := by
  apply check_from_cache sample ((9,49),11727) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 57 9 50
private theorem check9_9 : sample.check ((9,50),11540) entries=true := by
  apply check_from_cache sample ((9,50),11540) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 57 9 51
private theorem check9_10 : sample.check ((9,51),11330) entries=true := by
  apply check_from_cache sample ((9,51),11330) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 57 9 52
private theorem check9_11 : sample.check ((9,52),11060) entries=true := by
  apply check_from_cache sample ((9,52),11060) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,41),11825) entries && (sample.check ((9,42),11920) entries && (sample.check ((9,43),12004) entries && (sample.check ((9,44),12036) entries && (sample.check ((9,45),12054) entries && (sample.check ((9,46),12018) entries && (sample.check ((9,47),11965) entries && (sample.check ((9,48),11856) entries && (sample.check ((9,49),11727) entries && (sample.check ((9,50),11540) entries && (sample.check ((9,51),11330) entries && (sample.check ((9,52),11060) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N57
