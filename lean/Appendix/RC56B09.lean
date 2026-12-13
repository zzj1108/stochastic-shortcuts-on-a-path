import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols9_0 : List Nat := columnHints% 56 14 46
private theorem check9_0 : sample.check ((14,46),11290) entries=true := by
  apply check_from_cache sample ((14,46),11290) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 56 14 47
private theorem check9_1 : sample.check ((14,47),11200) entries=true := by
  apply check_from_cache sample ((14,47),11200) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 56 14 48
private theorem check9_2 : sample.check ((14,48),11088) entries=true := by
  apply check_from_cache sample ((14,48),11088) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_3 : sample.check ((14,49),10914) entries=true := by decide +kernel
private theorem check9_4 : sample.check ((15,40),10808) entries=true := by decide +kernel
private theorem check9_5 : sample.check ((15,41),10970) entries=true := by decide +kernel
private def cols9_6 : List Nat := columnHints% 56 15 42
private theorem check9_6 : sample.check ((15,42),11076) entries=true := by
  apply check_from_cache sample ((15,42),11076) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 56 15 43
private theorem check9_7 : sample.check ((15,43),11167) entries=true := by
  apply check_from_cache sample ((15,43),11167) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 56 15 44
private theorem check9_8 : sample.check ((15,44),11200) entries=true := by
  apply check_from_cache sample ((15,44),11200) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 56 15 45
private theorem check9_9 : sample.check ((15,45),11215) entries=true := by
  apply check_from_cache sample ((15,45),11215) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 56 15 46
private theorem check9_10 : sample.check ((15,46),11170) entries=true := by
  apply check_from_cache sample ((15,46),11170) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check9_11 : sample.check ((15,47),11104) entries=true := by decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,46),11290) entries && (sample.check ((14,47),11200) entries && (sample.check ((14,48),11088) entries && (sample.check ((14,49),10914) entries && (sample.check ((15,40),10808) entries && (sample.check ((15,41),10970) entries && (sample.check ((15,42),11076) entries && (sample.check ((15,43),11167) entries && (sample.check ((15,44),11200) entries && (sample.check ((15,45),11215) entries && (sample.check ((15,46),11170) entries && (sample.check ((15,47),11104) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N56
