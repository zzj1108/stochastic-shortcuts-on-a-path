import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols9_0 : List Nat := columnHints% 49 8 38
private theorem check9_0 : sample.check ((8,38),7610) entries=true := by
  apply check_from_cache sample ((8,38),7610) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 49 8 39
private theorem check9_1 : sample.check ((8,39),7600) entries=true := by
  apply check_from_cache sample ((8,39),7600) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 49 8 40
private theorem check9_2 : sample.check ((8,40),7576) entries=true := by
  apply check_from_cache sample ((8,40),7576) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 49 8 41
private theorem check9_3 : sample.check ((8,41),7504) entries=true := by
  apply check_from_cache sample ((8,41),7504) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 49 8 42
private theorem check9_4 : sample.check ((8,42),7415) entries=true := by
  apply check_from_cache sample ((8,42),7415) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 49 8 43
private theorem check9_5 : sample.check ((8,43),7276) entries=true := by
  apply check_from_cache sample ((8,43),7276) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 49 8 44
private theorem check9_6 : sample.check ((8,44),7117) entries=true := by
  apply check_from_cache sample ((8,44),7117) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 49 8 45
private theorem check9_7 : sample.check ((8,45),6906) entries=true := by
  apply check_from_cache sample ((8,45),6906) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 49 8 46
private theorem check9_8 : sample.check ((8,46),6672) entries=true := by
  apply check_from_cache sample ((8,46),6672) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 49 8 47
private theorem check9_9 : sample.check ((8,47),6384) entries=true := by
  apply check_from_cache sample ((8,47),6384) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 49 9 29
private theorem check9_10 : sample.check ((9,29),6434) entries=true := by
  apply check_from_cache sample ((9,29),6434) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 49 9 30
private theorem check9_11 : sample.check ((9,30),6650) entries=true := by
  apply check_from_cache sample ((9,30),6650) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,38),7610) entries && (sample.check ((8,39),7600) entries && (sample.check ((8,40),7576) entries && (sample.check ((8,41),7504) entries && (sample.check ((8,42),7415) entries && (sample.check ((8,43),7276) entries && (sample.check ((8,44),7117) entries && (sample.check ((8,45),6906) entries && (sample.check ((8,46),6672) entries && (sample.check ((8,47),6384) entries && (sample.check ((9,29),6434) entries && (sample.check ((9,30),6650) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N49
